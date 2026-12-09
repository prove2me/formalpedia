-- Prove2me | Theorems.hex_0a.hex_88.Thm_P2M_GlobalTheory_T_exists_nat_smul_mem_lattice__ec886608fa64
-- name    : P2M_GlobalTheory_T_exists_nat_smul_mem_lattice__ec886608fa64
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:02:27.6226+00:00
-- url     : https://prove2.me/theorems/0a885d02-4eb3-57b0-820c-cc54ce1b1011
-- title:
--   P2 M Global Theory T exists nat smul mem lattice  ec886608fa64: P2 M Global Theory T exists nat smul mem lattice  ec886608fa64
-- statement:
--   The P2 M Global Theory T exists nat smul mem lattice  ec886608fa64 construction uses the P2 M Global Theory T exists nat smul mem lattice  ec886608fa64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIsIntegralIwasawaDecompositionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIsIntegralIwasawaDecompositionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIsIntegralIwasawaDecomposition
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_29.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIsIntegralIwasawaDecompositionStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_nat_smul_mem_lattice__ec886608fa64 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (v : Fin N → E), ∃ d : ℕ, 0 < d ∧ (d : E) • v ∈ X.Λ := by sorry

alias «GlobalTheory».«T».«exists_nat_smul_mem_lattice'» := P2M_GlobalTheory_T_exists_nat_smul_mem_lattice__ec886608fa64
