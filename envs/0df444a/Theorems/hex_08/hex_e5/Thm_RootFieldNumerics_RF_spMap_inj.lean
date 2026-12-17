-- Prove2me | Theorems.hex_08.hex_e5.Thm_RootFieldNumerics_RF_spMap_inj
-- name    : RootFieldNumerics.RF.spMap_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:50.958998+00:00
-- url     : https://prove2.me/theorems/08e50ac1-e1f8-5432-8a5c-a2b8fc118e6d
-- title:
--   RF: sp Map inj
-- statement:
--   The RF construction uses the sp Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SpecMapFactorisation.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SpecMapFactorisation.lean#L21-L22

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_3e.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfParts
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfResolutionGagaStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatZeroFromResolutionAndGagaStatement
import Definitions.hex_55.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatFirstFromResolutionAndGagaStatement
import Definitions.hex_8e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormulaStatement
import Definitions.hex_fc.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompatStatement
import Definitions.hex_6e.hex_69.Def_Development_WeilBound_CoreStatements_FlagImmersions_SpecMapFactorisation
import Theorems.hex_55.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_spMap_inj
import Theorems.hex_f7.hex_bd.Thm_GlobalTheory_FamRep_spMap_inj
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_47.hex_66.Thm_GlobalTheory_KS_KerZero_spMap_inj
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_LevelGroup_spMap_inj
import Theorems.hex_6c.hex_5f.Thm_GlobalTheory_Reg_CellChart_spMap_inj
import Theorems.hex_23.hex_2f.Thm_GlobalTheory_ZM_CoordChart_spMap_inj
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_ZM_DenseFib_spMap_inj
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_inj
import Theorems.hex_fa.hex_87.Thm_PositivityTheory_HtPt_Ml_spMap_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF

theorem RootFieldNumerics.RF.spMap_inj {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S} (h : spMap f = spMap g) : f = g := by sorry
