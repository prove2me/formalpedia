-- Prove2me | Theorems.hex_3c.hex_63.Thm_GlobalTheory_LocM_Stages_bs_loc
-- name    : GlobalTheory.LocM.Stages.bs_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:32:14.522396+00:00
-- url     : https://prove2.me/theorems/3c63dd8a-a8e9-58f5-b8a1-e769f518d4f9
-- title:
--   Stages: bs loc
-- statement:
--   The Stages construction uses the bs loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MultiplicationLatticeSecond.lean#L724-L724
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MultiplicationLatticeSecond.lean#L724-L724

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ}
variable {S : Sig A N j} {κ : Lv A} {p : ℕ}
attribute [instance] FrmSt.lvAdd FrmSt.lvMod
attribute [instance] BdySt.iRr BdySt.iRd BdySt.iRl BdySt.iRn BdySt.iRi BdySt.iRc BdySt.iYa BdySt.iYm BdySt.iXa BdySt.iXm BdySt.iSg BdySt.iSk BdySt.iSm BdySt.iSt
attribute [instance] ThgSt.atAdd ThgSt.atFin ThgSt.thGrp ThgSt.snAdd ThgSt.snMod
attribute [instance] JetSt.jAdd JetSt.jMod JetSt.fbAdd JetSt.fbMod
attribute [instance] EvlSt.lgAdd EvlSt.lbAdd EvlSt.ltAdd
attribute [instance] HTpSt.tpAdd HTpSt.omAdd HTpSt.omMod HTpSt.tcAdd HTpSt.tcMod
attribute [instance] HTmSt.obAdd HTmSt.obMod
open GlobalTheory.LocM.Stages
variable {ct : At S κ p} (st : Stages ct)

theorem GlobalTheory.LocM.Stages.bs_loc (b : Option ℕ) : bs st.loc b = ct.B.X b := by sorry
