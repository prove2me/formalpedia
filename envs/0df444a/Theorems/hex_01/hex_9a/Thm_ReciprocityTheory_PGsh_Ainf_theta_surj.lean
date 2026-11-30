-- Prove2me | Theorems.hex_01.hex_9a.Thm_ReciprocityTheory_PGsh_Ainf_theta_surj
-- name    : ReciprocityTheory.PGsh.Ainf.theta_surj
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:33:51.081535+00:00
-- url     : https://prove2.me/theorems/019a5519-6e4f-43a7-be8a-f25f0fec61ec
-- title:
--   Ainf: theta surj
-- statement:
--   The Ainf construction uses the theta surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/AinfFacts.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/AinfFacts.lean#L56-L57

import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_DualLattices_Imports
import Definitions.hex_4f.hex_96.Def_ReciprocityTheory_DualLattices_ATowerInh
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal
open ReciprocityTheory ReciprocityTheory.PGsh
open ReciprocityTheory.PGsh.Ainf
variable (p : ℕ) [hp : Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} (O : Type) [CommRing O] [Algebra O C]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]

theorem ReciprocityTheory.PGsh.Ainf.theta_surj (hv : v.Integers O) : Function.Surjective (fontaineTheta O p) := by sorry
