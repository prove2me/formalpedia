-- Prove2me | solution 2 for PositivityTheory.ThKG.Loc.Iwa.inD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:50.196335+00:00
-- url     : https://prove2.me/submissions/96ad3a6d-704b-42b4-b4ae-45749f817c94

import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
namespace PositivityTheory.ThKG.Loc.Iwa
theorem _root_.solution {δ : F} (hδ : InD δ) (o : 𝓞 E) : InD (algebraMap F E δ * o) := fun a => by
  rw [← Algebra.trace_trace (S := F), show (a : E) * (algebraMap F E δ * o) = δ • ((a * o : 𝓞 E) : E) by
    rw [Algebra.smul_def]; push_cast; ring, map_smul, smul_eq_mul, mul_comm]
  have hi : IsIntegral ℤ (Algebra.trace F E ((a * o : 𝓞 E) : E)) := Algebra.isIntegral_trace (a * o).isIntegral_coe
  exact hδ ⟨_, hi⟩
end PositivityTheory.ThKG.Loc.Iwa
