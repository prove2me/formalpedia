-- Prove2me | solution 1 for GlobalTheory.HalfCompare.exists_place_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:44.249544+00:00
-- url     : https://prove2.me/submissions/5cf2ef66-6734-4c72-98b1-7dac72f5580b

import Mathlib
import Definitions.hex_cb.hex_43.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_HalfNorm
import Definitions.hex_ca.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistCoverDesign
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Theorems.hex_4a.hex_ae.Thm_GlobalTheory_HalfCompare_exists_place_of_dvd_absNorm
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HalfCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Level Coeff Moduli)
variable {D : D7}
namespace GlobalTheory.HalfCompare
theorem _root_.solution {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal := by
  have h : p ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) := by
    rw [Ideal.absNorm_span_natCast]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  exact (exists_place_of_dvd_absNorm hp _ h).imp fun _ h => h.1
end GlobalTheory.HalfCompare
