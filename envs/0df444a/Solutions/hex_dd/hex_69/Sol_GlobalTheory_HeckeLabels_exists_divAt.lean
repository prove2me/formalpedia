-- Prove2me | solution 1 for GlobalTheory.HeckeLabels.exists_divAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:12.663707+00:00
-- url     : https://prove2.me/submissions/cf59d1aa-f7fb-4355-a5ec-c62e477e6f23

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_e0.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemConj
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_HeckeLabels_exists_div_iff
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_77.Thm_GlobalTheory_PlaceComp_isIdemOf_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.HeckeLabels
open Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR Formalism.IndefR.Mult GlobalTheory.IndefiniteRowSideFullHecke.GoodReductionModelReading
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.HeckeLabels
theorem _root_.solution {V V' : HSp D} (hr : V.rank = V'.rank) {P : HeightOneSpectrum (𝓞 D.host.E)}
    {e f : Formalism.L2.Theta.AE D} (hP : IsPrimeIdem P e f) {ϖ : D.host.E} {d : List ℤ} {α : GA D V} (hα : SuppF V f α)
    (hd : DivAt V e ϖ d α) : ∃ α' : GA D V', SuppF V' f α' ∧ DivAt V' e ϖ d α' := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  obtain ⟨v, hf, hef⟩ : ∃ v, GlobalTheory.PlaceComp.IsIdemOf D.host.E v f ∧ e * f = e := by
    rcases id hP with ⟨⟨⟨h1, h2, v, ε, ⟨a, rfl, a1, a2⟩, h3⟩, -⟩, rfl⟩ | ⟨rfl, ⟨v, ε, ⟨a, rfl, a1, a2⟩, h3⟩, -⟩
    · exact ⟨v, h3 ▸ GlobalTheory.PlaceComp.isIdemOf_algebraMap a1 a2, by rw [mul_add, h1, h2, add_zero]⟩
    · exact ⟨v, h3 ▸ GlobalTheory.PlaceComp.isIdemOf_algebraMap a1 a2, ((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 P f f hP).1⟩
  obtain ⟨α', h1, h2⟩ := (exists_div_iff (E := D.host.E) D.sp.cm V' hf hef ϖ (fun i => d.getD i 0) rfl).2
    ((exists_div_iff (E := D.host.E) D.sp.cm V hf hef ϖ (fun i => d.getD i 0) hr).1 ⟨α, hα, hd.2⟩)
  exact ⟨α', h1, hd.1.trans hr, h2⟩
end GlobalTheory.HeckeLabels
