-- Prove2me | Theorems.hex_10.hex_87.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant_coe__Q_067c58940308
-- name    : P2M_PositivityTheory_LocInh_GaloisCommutant_coe__Q_067c58940308
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:26:19.510365+00:00
-- url     : https://prove2.me/theorems/1087975c-f4e4-5eb4-a427-03e4292a7fce
-- title:
--   P2 M Positivity Theory Loc Inh Galois Commutant coe  Q 067c58940308: P2 M Positivity Theory Loc Inh Galois Commutant coe  Q 067c58940308
-- statement:
--   The P2 M Positivity Theory Loc Inh Galois Commutant coe  Q 067c58940308 construction uses the P2 M Positivity Theory Loc Inh Galois Commutant coe  Q 067c58940308 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L67-L68

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh_GaloisCommutant_coe__Q_067c58940308 (g : GQ l) :
    ((χQ l g : ℚ_[l]ˣ) : ℚ_[l]) = ((cycloChar ⊥ (Per6.toBot g) : ℤ_[l]) : ℚ_[l]) := by sorry

alias «PositivityTheory».«LocInh».«GaloisCommutant».«coe_χQ» := P2M_PositivityTheory_LocInh_GaloisCommutant_coe__Q_067c58940308
