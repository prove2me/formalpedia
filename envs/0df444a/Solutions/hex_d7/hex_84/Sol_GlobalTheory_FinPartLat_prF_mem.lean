-- Prove2me | solution 1 for GlobalTheory.FinPartLat.prF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:35.976867+00:00
-- url     : https://prove2.me/submissions/902cc01c-ccc3-488b-8aea-ad0673a338c4

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
import Theorems.hex_1c.hex_08.Thm_GlobalTheory_FinPartLat_smul_incV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.FinPartLat
open scoped TensorProduct Matrix
open IsDedekindDomain
namespace GlobalTheory.FinPartLat
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (X : Spc F E n) (z : Fin n → AF F ⊗[F] E) (hz : z ∈ GlobalTheory.ThK.latHat X) :
    (fun i => prF F E (z i)) ∈ Formalism.MainNotions.StandardLattice.latHat F E (X.L : Set (Fin n → E)) := by
  have hle : GlobalTheory.ThK.latHat X ≤ (Formalism.MainNotions.StandardLattice.latHat F E (X.L : Set (Fin n → E))).comap
      ((prF F E).toLinearMap.compLeft (Fin n)).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, -, ha, x, hx, rfl⟩
    refine AddSubgroup.subset_closure ⟨sndA F a, fun v => ha v, x, hx, ?_⟩
    funext i
    show prF F E ((a • GlobalTheory.ThK.incV F x) i) = _
    rw [smul_incV]
    rfl
  exact hle hz
end GlobalTheory.FinPartLat
