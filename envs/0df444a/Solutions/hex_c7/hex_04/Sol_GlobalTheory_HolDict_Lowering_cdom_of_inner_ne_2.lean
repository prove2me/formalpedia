-- Prove2me | solution 2 for GlobalTheory.HolDict.Lowering.cdom_of_inner_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:13.552261+00:00
-- url     : https://prove2.me/submissions/184efbcc-c155-454a-95cf-2d231bc948ff

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmoduleStatement
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
import Theorems.hex_f5.hex_ce.Thm_GlobalTheory_HolDict_Lowering_exists_wt_of_inner_ne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
open Formalism.REAL
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool} {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.Lowering
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (lam : Fin n → ℝ) {ν : Fin n → ℝ} {y : H}
    (hy : IsWtOn (Kset ε) σ ν y) {w : H} (hw : w ∈ lowKSub ε lam σ) (hwy : ⟪w, y⟫_ℂ ≠ 0) :
    CDom ε ν (Formalism.QuantumDeterminants.lowK ε lam) := by
  by_contra hn
  have h : lowKSub ε lam σ ≤ (ℂ ∙ y)ᗮ := by
    refine sSup_le fun S hS x hx => ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    by_contra hx0
    haveI := hS.1
    obtain ⟨y', h1, h2, h3⟩ := exists_wt_of_inner_ne hσ hS.2.1 hy hx hx0
    exact hn (hS.2.2.2.2 ν y' h1 h2 h3)
  exact hwy (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h hw))
end GlobalTheory.HolDict.Lowering
