-- Prove2me | Theorems.hex_16.hex_08.Thm_GlobalTheory_HermExt_isBC_extFam
-- name    : GlobalTheory.HermExt.isBC_extFam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:18.883715+00:00
-- url     : https://prove2.me/theorems/1608d93b-1a19-51e5-a4fd-1d000fed6f6d
-- title:
--   Herm Ext: is BC ext Fam
-- statement:
--   The Herm Ext construction uses the is BC ext Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFamilyBaseChangeExists.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFamilyBaseChangeExists.lean#L64-L72

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyBaseChangeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HermExt
open Matrix
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {m : ℕ}

theorem GlobalTheory.HermExt.isBC_extFam (h : HermFam K (Fin m → K)) : IsBC h (extFam (K' := K') h) := by sorry
