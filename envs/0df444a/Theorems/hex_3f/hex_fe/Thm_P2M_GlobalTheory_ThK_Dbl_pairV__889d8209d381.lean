-- Prove2me | Theorems.hex_3f.hex_fe.Thm_P2M_GlobalTheory_ThK_Dbl_pairV__889d8209d381
-- name    : P2M_GlobalTheory_ThK_Dbl_pairV__889d8209d381
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:28:56.599259+00:00
-- url     : https://prove2.me/theorems/3ffec8b8-b9e9-5c00-9604-c288901f97cc
-- title:
--   P2 M Global Theory Th K Dbl pair V  889d8209d381: P2 M Global Theory Th K Dbl pair V  889d8209d381
-- statement:
--   The P2 M Global Theory Th K Dbl pair V  889d8209d381 construction uses the P2 M Global Theory Th K Dbl pair V  889d8209d381 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/NonZero.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/NonZero.lean#L30-L33

import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_e7.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NonZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem P2M_GlobalTheory_ThK_Dbl_pairV__889d8209d381 (h : IsTriple B G X om om') :
    IsPair B G.M' X.α (X.α / X.β) om' G.q (a' - G.q) (a + a' - (G.p + G.q)) (G.p + G.q) := by sorry

alias «GlobalTheory».«ThK».«Dbl».«pairV'» := P2M_GlobalTheory_ThK_Dbl_pairV__889d8209d381
