-- Prove2me | solution 1 for MassDataLevelSSteps.LatTop.isCompact_kloc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:41:52.496658+00:00
-- url     : https://prove2.me/submissions/b0923168-ea3b-4f1e-bd3b-417c9718d49e

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Theorems.hex_a0.hex_6b.Thm_MassDataLevelSSteps_LatTop_intCast_ne_zero_Fv
import Theorems.hex_58.hex_4a.Thm_MassDataLevelSSteps_LatTop_exists_common_mult
import Theorems.hex_07.hex_39.Thm_MassDataLevelSSteps_LatTop_isOpen_latLoc
import Theorems.hex_8e.hex_ed.Thm_MassDataLevelSSteps_LatTop_isCompact_matStab
import Theorems.hex_c2.hex_e3.Thm_MassDataLevelSSteps_LatTop_kloc_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_82.hex_a0.Thm_MassDataLevelSSteps_LatTop_isCompact_latLoc
import Theorems.hex_ec.hex_0d.Thm_MassDataLevelSSteps_LatTop_ratV_zsmul_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
variable (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤)
  (hfg : L.FG)
include hL hfg
namespace MassDataLevelSSteps.LatTop
theorem _root_.solution :
    IsCompact (Kloc (E := E) v (L : Set (Fin n → E)) : Set (GL (Fin n) (Fv F v ⊗[F] E))) := by
  classical
  set M := latLoc (E := E) v (L : Set (Fin n → E))
  have hMc := isCompact_latLoc v L hfg
  have hMo := isOpen_latLoc v L hL
  have hMcl : IsClosed (M : Set (Fin n → Fv F v ⊗[F] E)) := M.toAddSubgroup.isClosed_of_isOpen hMo
  obtain ⟨N, hN0, hNmem⟩ := exists_common_mult L hL (fun j : Fin n => (Pi.single j (1 : E) : Fin n → E))
  have hcol : ∀ j, (N : Fv F v) • (Pi.single j 1 : Fin n → Fv F v ⊗[F] E) ∈ M := by
    intro j
    rw [Algebra.TensorProduct.one_def, ← ratV_zsmul_single v N j (1 : E)]
    exact Submodule.subset_span ⟨_, hNmem j, rfl⟩
  have hSc := isCompact_matStab hMc hMcl (N : Fv F v) (intCast_ne_zero_Fv v hN0) hcol
  rw [kloc_eq]
  have e : {g : GL (Fin n) (Fv F v ⊗[F] E) | ((g : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) ∈
          matStab (M : Set (Fin n → Fv F v ⊗[F] E)) ∧
        (((g⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) ∈
          matStab (M : Set (Fin n → Fv F v ⊗[F] E))} =
      Units.embedProduct _ ⁻¹' (matStab (M : Set (Fin n → Fv F v ⊗[F] E)) ×ˢ
        (MulOpposite.op '' matStab (M : Set (Fin n → Fv F v ⊗[F] E)))) := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ⟨_, h2, rfl⟩⟩
    · rintro ⟨h1, y, hy, hyg⟩
      refine ⟨h1, ?_⟩
      have hy' : y = (((g⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) :=
        MulOpposite.op_injective hyg
      rwa [hy'] at hy
  rw [e]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hSc.prod (hSc.image MulOpposite.continuous_op))
end MassDataLevelSSteps.LatTop
