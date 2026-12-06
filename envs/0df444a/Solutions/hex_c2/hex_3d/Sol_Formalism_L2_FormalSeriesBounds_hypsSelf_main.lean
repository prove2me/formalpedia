-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.hypsSelf_main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:29.603106+00:00
-- url     : https://prove2.me/submissions/a77c4269-465a-4fc9-98ca-2cc60b29a78f

import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_1a.hex_e2.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqSelfOfUnitGerm
import Definitions.hex_32.hex_e9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfCuts
import Definitions.hex_e7.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStabSelf
import Definitions.hex_5b.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLogConstantCoeff
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Definitions.hex_e4.hex_4f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAxesSelfSt
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_fc.hex_a4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMain
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_CharacterGerms_CoefficientIdentitySelfConjugate
import Definitions.hex_df.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieVals
import Definitions.hex_af.hex_4b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfU
import Definitions.hex_41.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjHolds
import Definitions.hex_53.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMainS
import Theorems.hex_ef.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_germ_zero_self_conjugate
import Theorems.hex_f7.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_axesSelf_holds
import Theorems.hex_e4.hex_50.Thm_Formalism_L2_FormalSeriesBounds_cEqSelf_holds
import Theorems.hex_49.hex_96.Thm_Formalism_L2_FormalSeriesBounds_cartesian_self_conj_of_stability
import Theorems.hex_36.hex_47.Thm_Formalism_L2_FormalSeriesBounds_hStabSelf_holds
import Theorems.hex_ad.hex_07.Thm_Formalism_L2_FormalSeriesBounds_hypotheses_of_self_labelling_unramified
import Theorems.hex_1b.hex_9e.Thm_Formalism_L2_FormalSeriesBounds_independence_bound_self_conjugate
import Theorems.hex_22.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_labSGeo_of_core
import Theorems.hex_91.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_ptSelf_holds
import Theorems.hex_5d.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_self_charts_of_nondegenerate
import Theorems.hex_1f.hex_46.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_self_unconditional
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds Formalism.L2.Pj NumberField Formalism.L2.FormalSeriesBounds.RF
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
variable {Xo c}
variable {C : Type} [Field C] [CharZero C] {V : VF C}
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {Orb : Type} [Fintype Orb]
theorem solution (G : GeoInS Xo c) (hstar : ∀ a : 𝓞 E, star a = H.bar a)
    {C3 : IntChart T io y} {ι : T.Fr →+* C} (hι : EmbOK T V ι)
    (hd : ¬ ((V.l : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ (𝓞 E)))) {k : ℕ}
    {Y : FBChart C V (𝓞 E) (chD C3.ch)} (hY : IsBC C3 ι k Y) {lab : LabS E C Orb 2}
    (ha : LabSArith V io ι lab) (hr : lab.RankOK Dw) (o : Orb) :
    (Y.rawSelf (selfOfLab ha (labSGeo_of_core Xo c G.lab hstar T io y C3 C V ι hι k Y hY Orb 2 lab ha) o)).Hyps V := by
  exact hypotheses_of_self_labelling_unramified (cartesian_self_conj_of_stability ptSelf_holds hStabSelf_holds) axesSelf_holds SelfConjugateGermZero.germ_zero_self_conjugate cEqSelf_holds independence_bound_self_conjugate
    (rank_maximal_self_charts_of_nondegenerate Xo c rank_maximal_self_unconditional G.ndg) G.ch hstar hι hd hY ha _ hr o
