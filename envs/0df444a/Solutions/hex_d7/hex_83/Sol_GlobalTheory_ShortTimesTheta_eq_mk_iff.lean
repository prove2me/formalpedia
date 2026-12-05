-- Prove2me | solution 1 for GlobalTheory.ShortTimesTheta.eq_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:36.840512+00:00
-- url     : https://prove2.me/submissions/527d2808-c5fc-48d5-b37f-026162044237

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffMoreColumns
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsBetaUnitBlock
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValueStatement
import Definitions.hex_d8.hex_9e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BaseClassMove
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevel
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_07.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TotalDegreeLeOfRowDeg
import Definitions.hex_75.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortMulThetaMemSpan
import Theorems.hex_d5.hex_89.Thm_GlobalTheory_ShortTimesTheta_pd_mem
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
open GlobalTheory GlobalTheory.ShortTimesTheta
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.FormTies GlobalTheory.IndefiniteRowSideFullHecke.BlockLatticeAdmissibility
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {n : ℕ} (d : DeltaDat Xo c n) (hd : d.IsLev) (x : Dw.La) (q : LevQ Dw d.l₂) :
    q = Submodule.Quotient.mk ((d.pd : 𝓞 E) • x) ↔ levRep q ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La) ∧
      levRep q - (d.pd : 𝓞 E) • x ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La) := by
  obtain ⟨h1, h2⟩ := pd_mem d hd
  have hq : Submodule.Quotient.mk (levRep q) = q := Classical.choose_spec (Submodule.Quotient.mk_surjective _ q)
  have hp : (d.pd : 𝓞 E) • x ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La) := Submodule.smul_mem_smul h1 trivial
  conv_lhs => rw [← hq, Submodule.Quotient.eq, hd.2.2.2.1]
  constructor
  · intro h
    refine ⟨?_, Submodule.smul_mono_left Ideal.mul_le_left h⟩
    simpa using add_mem (Submodule.smul_mono_left Ideal.mul_le_right h) hp
  · rintro ⟨ha, hb⟩
    have hc := sub_mem ha hp
    generalize levRep q - (d.pd : 𝓞 E) • x = v at hb hc
    obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 (h2 ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ l.Mb ⊔ d.I)
    have e : v = a • v + b • v := by rw [← add_smul, hab, one_smul]
    rw [e]
    refine add_mem ?_ ?_
    · rw [Submodule.mul_smul]; exact Submodule.smul_mem_smul ha hc
    · rw [mul_comm, Submodule.mul_smul]; exact Submodule.smul_mem_smul hb' hb
