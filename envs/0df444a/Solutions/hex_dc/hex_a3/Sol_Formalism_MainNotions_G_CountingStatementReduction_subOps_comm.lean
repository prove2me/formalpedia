-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:57:29.195817+00:00
-- url     : https://prove2.me/submissions/7ff2be63-2cdc-4929-9cc7-85bb0dbe45f5

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_08.hex_6e.Thm_Formalism_MainNotions_G_CountingStatementReduction_isoProjSet_comm_abs
import Theorems.hex_a3.hex_5b.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_top
import Theorems.hex_c8.hex_6c.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_comm_op
import Theorems.hex_9a.hex_a4.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_stable_commuting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) {n' : ℕ} (Lt : Letters (Fin N)) (S S' : Set (Fin N)) (hS : S ⊆ S')
    (φ : Fin n → Fin r) (φ' : Fin n' → Fin r) (hφ : ∀ a, ∃ a', φ' a = φ a')
    (hRep : IsGLRep (subOps K Lt S φ)) (hRep' : IsGLRep (subOps K Lt S' φ'))
    (T : Set (Fin n → ℤ)) (T' : Set (Fin n' → ℤ)) (e e' : Module.End K (MvPolynomial (Fin N × Fin r) K))
    (he : IsIsoProjSet (subOps K Lt S φ) T e) (he' : IsIsoProjSet (subOps K Lt S' φ') T' e') :
    e * e' = e' * e := by
  refine (isoProjSet_comm_abs _ (subOps_top D Lt S' φ' hRep') T' e' he' e ?_).symm
  intro mu x hx
  exact isotypic_stable_commuting _ e (fun c d => subOps_comm_op D Lt S S' hS φ φ' hφ hRep T e he c d) mu x hx
end Formalism.MainNotions.G.CountingStatementReduction
