-- Prove2me | solution 1 for GlobalTheory.HodgeTateGlobal.rkOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:11:31.756935+00:00
-- url     : https://prove2.me/submissions/409d5aa8-dee0-41d5-8823-fdee8fdc5a40

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7}
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.HodgeTateGlobal
theorem _root_.solution (jc : KW p →+* ℂ) (τ : Emb D p) (τ₀ : D.what₂.Tau) (h : jc.comp τ = tauEmb D τ₀) (N j : ℕ) :
    rkOf (PsiOf D jc) N j τ = j := by
  unfold rkOf
  exact if_pos ⟨τ₀, h⟩
end GlobalTheory.HodgeTateGlobal
