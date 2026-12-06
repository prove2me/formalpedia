-- Prove2me | solution 1 for GlobalTheory.ThetaRuleValue.exists_field_isVtOver
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:17:40.549863+00:00
-- url     : https://prove2.me/submissions/1640e684-22cf-4bfc-9b15-fb1775fc4822

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_9f.hex_11.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDVal
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_f0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsVtOverIsUUOverBaseChange
import Definitions.hex_e0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatCoverLevelSections
import Definitions.hex_3c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleValueIntegralFramedPointExtensionFieldStatement
import Definitions.hex_15.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleIntegralPointValueBaseChange
import Theorems.hex_12.hex_b1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_pullSec
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_FramedBaseChange_isPullSec
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5e.hex_70.Thm_GlobalTheory_VtBaseChange_isVtOver_isUUOver_baseChange
import Theorems.hex_63.hex_75.Thm_GlobalTheory_exists_faithfullyFlat_isVtOver
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.ThetaRuleValue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {K : Type} [Field K] [Algebra c.F K] (y : FrPt Xo c K) (n : ℕ) (x : Fin n → Dw.La) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra c.F F) (κ : K →ₐ[c.F] F) (z : FrPt Xo c F)
      (Fs : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo z.x))),
      FrMap κ y z ∧
      ∀ b, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) z.s (levPt Xo z.x (x b)) (Fs b) := by
  obtain ⟨U, iU, jU, κ, u, G, hff, hu, hG⟩ :=
    exists_faithfullyFlat_isVtOver firstFiveLaws.1 E H Dw l Xo c K y n x
  have hκ : Function.Injective κ := hff.injective
  have : Nontrivial U := hκ.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal U
  let iF : Field (U ⧸ m) := Ideal.Quotient.field m
  let ψ : U →ₐ[c.F] U ⧸ m := Ideal.Quotient.mkₐ c.F m
  obtain ⟨z, hz⟩ := FramedBaseChange.exists_frMap firstFiveLaws.1 E H Dw l Xo c U (U ⧸ m) ψ u
  let h : ptO Xo z.x ⟶ ptO Xo u.x := Over.homMk (spMap ψ.toRingHom) hz.1.symm
  choose F' hF' using fun b => GermD.exists_pullSec Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2)
    (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) (G b)
  refine ⟨U ⧸ m, iF, inferInstance, ψ.comp κ, z, F', FramedBaseChange.trans κ ψ hu hz, fun b => ?_⟩
  have e : h ≫ levPt Xo u.x (x b) = levPt Xo z.x (x b) := by
    unfold levPt
    rw [← Category.assoc, comp_toUnit]
  rw [← e]
  exact (GlobalTheory.VtBaseChange.isVtOver_isUUOver_baseChange E H Dw l Xo l.M (l.Mb ^ 2) _ _ h u.s z.s
    (GlobalTheory.FramedBaseChange.isPullSec ψ hz h rfl) (G b) (F' b) (hF' b)).1 _ (hG b)
