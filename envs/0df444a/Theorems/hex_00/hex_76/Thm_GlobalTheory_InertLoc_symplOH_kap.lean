-- Prove2me | Theorems.hex_00.hex_76.Thm_GlobalTheory_InertLoc_symplOH_kap
-- name    : GlobalTheory.InertLoc.symplOH_kap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:22:01.318974+00:00
-- url     : https://prove2.me/theorems/0076bd60-98e8-5f19-82de-150336439e6d
-- title:
--   Inert Loc: sympl OH kap
-- statement:
--   The Inert Loc construction uses the sympl OH kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PiEqOfFinPart.lean#L332-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PiEqOfFinPart.lean#L332-L336

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiEqOfFinPart
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.InertLoc
open Formalism.UG (intL IsUnramInv UJ GLint cT cT_mul cT_one)
open GlobalTheory.LatticeStable GlobalTheory.SplitScalar GlobalTheory.SplitHomLattice
variable {D : D7} {P : HeightOneSpectrum (𝓞 D.host.E)} {e : AE D} {σ : LP D P →+* LP D P} {π : AE D →+* LP D P}
variable {S T : HSp D} {βS : GL (Fin S.rank) (LP D P)} {βT : GL (Fin T.rank) (LP D P)} {c : LP D P}
variable {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.InertLoc.symplOH_kap (h : Chart e σ π) (hS : Frame S e σ π βS) (hT : Frame T e σ π βT)
    (x y : Matrix (Fin T.rank) (Fin S.rank) (LP D P)) :
    ψ (symplOH S T (kap h βS βT c x) (kap h βS βT c y)) = th ψ h c (2⁻¹ * Matrix.trace (cT σ y * x)) := by sorry
