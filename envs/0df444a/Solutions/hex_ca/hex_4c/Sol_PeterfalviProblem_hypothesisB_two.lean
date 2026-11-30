-- Prove2me | solution 1 for PeterfalviProblem.hypothesisB_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:55:39.007192+00:00
-- url     : https://prove2.me/submissions/e7fd9a15-a958-45c0-9a61-eaa70ebe4049

import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Definitions.hex_7f.hex_61.Def_PeterfalviProblem_Main
import Theorems.hex_64.hex_f2.Thm_PeterfalviProblem_map_primeLine_conj_sigmaSL2_le_normalizer
import Theorems.hex_39.hex_0f.Thm_PeterfalviProblem_map_primeLine_sigmaSL2_le_normalizer
import Theorems.hex_ae.hex_6c.Thm_PeterfalviProblem_not_two_dvd_card_zpowers_elemY
import Theorems.hex_d2.hex_10.Thm_PeterfalviProblem_sigmaSL2_injective


set_option autoImplicit false
open PeterfalviProblem
namespace PeterfalviProblem
theorem _root_.solution (q : ℕ) (hq : q ≠ 0) :
    HypothesisB 2 q (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 q)) :=
  ⟨sigmaSL2 q hq, sigmaSL2_injective q hq, Subgroup.zpowers SL2.elemY, inferInstance,
    inferInstance, not_two_dvd_card_zpowers_elemY q, SL2.elemY, Subgroup.mem_zpowers _,
    map_primeLine_sigmaSL2_le_normalizer q hq, map_primeLine_conj_sigmaSL2_le_normalizer q hq⟩
end PeterfalviProblem
