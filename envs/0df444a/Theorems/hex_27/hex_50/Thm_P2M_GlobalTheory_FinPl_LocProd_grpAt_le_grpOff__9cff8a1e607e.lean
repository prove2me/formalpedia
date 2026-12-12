-- Prove2me | Theorems.hex_27.hex_50.Thm_P2M_GlobalTheory_FinPl_LocProd_grpAt_le_grpOff__9cff8a1e607e
-- name    : P2M_GlobalTheory_FinPl_LocProd_grpAt_le_grpOff__9cff8a1e607e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:08:28.05002+00:00
-- url     : https://prove2.me/theorems/2750a300-716e-537c-ac2f-6726dde453a1
-- title:
--   P2 M Global Theory Fin Pl Loc Prod grp At le grp Off  9cff8a1e607e: P2 M Global Theory Fin Pl Loc Prod grp At le grp Off  9cff8a1e607e
-- statement:
--   The P2 M Global Theory Fin Pl Loc Prod grp At le grp Off  9cff8a1e607e construction uses the P2 M Global Theory Fin Pl Loc Prod grp At le grp Off  9cff8a1e607e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicPointEqProdSplitComponentsMulOff.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicPointEqProdSplitComponentsMulOff.lean#L46-L47

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_67.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlacesStatement
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_de.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicPointEqProdSplitComponentsMulOff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LocProd
variable {D : D7}

theorem P2M_GlobalTheory_FinPl_LocProd_grpAt_le_grpOff__9cff8a1e607e (V : HSp D) (P P' : Pl D → Prop) (h : ∀ w, P w → ¬ P' w) : grpAt V P ≤ grpOff V P' := by sorry

alias «GlobalTheory».«FinPl».«LocProd».«grpAt_le_grpOff'» := P2M_GlobalTheory_FinPl_LocProd_grpAt_le_grpOff__9cff8a1e607e
