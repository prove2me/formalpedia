-- Prove2me | solution 1 for GlobalTheory.ShortValueCompare.mem_of_forall_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:31:33.244886+00:00
-- url     : https://prove2.me/submissions/df2640f6-d2e3-470a-af5e-ab9e02fd6c8d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_NormFactorThetaValue
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ShortValueCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.GenusLatCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
omit [NumberField E] [IsCMField E]
namespace GlobalTheory.ShortValueCompare
theorem _root_.solution {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E)
    (h : ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ∧ k • x ∈ L) : x ∈ L := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ k • x ∈ L := by
    obtain ⟨k, hk, hx⟩ := h 2 Nat.prime_two
    exact ⟨k, Nat.pos_of_ne_zero fun e => hk (e ▸ dvd_zero 2), hx⟩
  obtain ⟨hd, hx⟩ := Nat.find_spec hex
  by_cases h1 : Nat.find hex = 1
  · rwa [h1, one_smul] at hx
  obtain ⟨k, hk, hkx⟩ := h _ (Nat.minFac_prime h1)
  refine absurd ((Nat.minFac_dvd _).trans ?_) hk
  by_contra hnd
  refine Nat.find_min hex (Nat.mod_lt k hd) ⟨Nat.pos_of_ne_zero fun e => hnd (Nat.dvd_of_mod_eq_zero e), ?_⟩
  have : (k % Nat.find hex) • x = k • x - (k / Nat.find hex) • Nat.find hex • x := by
    rw [eq_sub_iff_add_eq, smul_smul, ← add_smul, Nat.mod_add_div']
  rw [this]
  exact L.sub_mem hkx (nsmul_mem hx _)
end GlobalTheory.ShortValueCompare
