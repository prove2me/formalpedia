-- Prove2me | Theorems.hex_0b.hex_ee.Thm_P2M_GlobalTheory_EtC_PbfNatl_pull_htCast__870a2bae2e34
-- name    : P2M_GlobalTheory_EtC_PbfNatl_pull_htCast__870a2bae2e34
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:53.275417+00:00
-- url     : https://prove2.me/theorems/0beec9d0-de06-5aeb-be30-27ef103a8ec3
-- title:
--   P2 M Global Theory Et C Pbf Natl pull ht Cast  870a2bae2e34: P2 M Global Theory Et C Pbf Natl pull ht Cast  870a2bae2e34
-- statement:
--   The P2 M Global Theory Et C Pbf Natl pull ht Cast  870a2bae2e34 construction uses the P2 M Global Theory Et C Pbf Natl pull ht Cast  870a2bae2e34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackProjBundleFormulaMapOfFactor.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackProjBundleFormulaMapOfFactor.lean#L12-L14

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_07.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackProjBundleFormulaMapOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PbfNatl

theorem P2M_GlobalTheory_EtC_PbfNatl_pull_htCast__870a2bae2e34 (q : ℕ) {E E' : Spc} (f : E ⟶ E') {n i n' i' : ℤ} (hn : n = n') (hi : i = i') (x : Ht q E' n i) :
    pull _ f _ _ (Ht.cast hn hi x) = Ht.cast hn hi (pull _ f _ _ x : Ht q E n i) := by sorry

alias «GlobalTheory».«EtC».«PbfNatl».«pull_htCast'» := P2M_GlobalTheory_EtC_PbfNatl_pull_htCast__870a2bae2e34
