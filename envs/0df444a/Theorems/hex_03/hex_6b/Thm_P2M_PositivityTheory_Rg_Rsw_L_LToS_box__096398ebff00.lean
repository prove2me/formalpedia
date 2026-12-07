-- Prove2me | Theorems.hex_03.hex_6b.Thm_P2M_PositivityTheory_Rg_Rsw_L_LToS_box__096398ebff00
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LToS_box__096398ebff00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:02:30.188223+00:00
-- url     : https://prove2.me/theorems/036b5c26-91c8-571d-ae90-51ab1408866a
-- title:
--   P2 M Positivity Theory Rg Rsw L LTo S box  096398ebff00: P2 M Positivity Theory Rg Rsw L LTo S box  096398ebff00
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LTo S box  096398ebff00 construction uses the P2 M Positivity Theory Rg Rsw L LTo S box  096398ebff00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LToSA.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LToSA.lean#L44-L65

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBounds
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdele
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_9a.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LToSA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LToS
variable {D : D7} {a b c : ℕ}

theorem P2M_PositivityTheory_Rg_Rsw_L_LToS_box__096398ebff00 {S : Finset (Pl D)} {e : AE D} (he : IsIdem S e) {K : Set (AE D)} (hK : IsCompact K) :
    ∃ K' : Set (AE D), IsCompact K' ∧
      ∀ x, (∀ v ∉ S, cv D v x ∈ intLoc D.host.F D.host.E v) → e * x ∈ K → x ∈ K' := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LToS».«box₁» := P2M_PositivityTheory_Rg_Rsw_L_LToS_box__096398ebff00
