-- Prove2me | Theorems.hex_37.hex_78.Thm_PositivityTheory_Pf1_CLGD_Bridge_exists_mid
-- name    : PositivityTheory.Pf1.CLGD.Bridge.exists_mid
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:13:21.971816+00:00
-- url     : https://prove2.me/theorems/3778b5f1-60fe-5313-8af3-3cace8b8db6d
-- title:
--   Bridge: exists mid
-- statement:
--   The Bridge construction uses the exists mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/Bridge.lean#L34-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/Bridge.lean#L34-L64

import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Topology commutatorElement
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.Bridge
variable {G : Type*} [Group G]

theorem PositivityTheory.Pf1.CLGD.Bridge.exists_mid {U V : Subgroup G} (hUV : U ≤ V) (hc : ⁅V, V⁆ ≤ U) (hn0 : U.relIndex V ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpn : p ∣ U.relIndex V) :
    ∃ W : Subgroup G, U ≤ W ∧ W ≤ V ∧ U.relIndex W = p ∧ W.relIndex V * p = U.relIndex V := by sorry
