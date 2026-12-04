-- Prove2me | Theorems.hex_46.hex_a5.Thm_GlobalTheory_FreeDedekindQuotient_dedekind_of_concrete
-- name    : GlobalTheory.FreeDedekindQuotient.dedekind_of_concrete
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:34.420619+00:00
-- url     : https://prove2.me/theorems/46a504e5-32ca-51eb-9e53-db0ad727a278
-- title:
--   Free Dedekind Quotient: dedekind of concrete
-- statement:
--   The Free Dedekind Quotient construction uses the dedekind of concrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L81-L94

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_f2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRing
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FreeDedekindQuotient
open Formalism.BasicNotions NumberField

theorem GlobalTheory.FreeDedekindQuotient.dedekind_of_concrete (D : D7) (h : Function.Injective D.what₂.OtoLL ∧
    ∃ F : Subfield D.what₂.LL, ∀ x, x ∈ D.what₂.OtoLL.range ↔ x ∈ F ∧ IsIntegral ℤ x) :
    IsDedekindDomain D.what₂.O := by sorry
