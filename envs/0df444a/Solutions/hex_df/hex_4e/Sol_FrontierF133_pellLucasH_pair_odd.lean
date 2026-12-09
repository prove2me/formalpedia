-- Prove2me | solution 1 for FrontierF133.pellLucasH_pair_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:31:10.615272+00:00
-- url     : https://prove2.me/submissions/00f1f593-8c2a-4367-b592-ca452f14c216

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (m : Nat) :
    pellLucasH m % 2 = 1 ∧ pellLucasH (m + 1) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hrec : pellLucasH (k + 2) = 2 * pellLucasH (k + 1) + pellLucasH k := rfl
    have hkm : pellLucasH k % 2 = 1 := ih.1
    exact ⟨ih.2, by rw [hrec]; omega⟩
