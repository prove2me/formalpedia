-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_h1SUnitsToSPic_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:23:59.825169+00:00
-- url     : https://prove2.me/submissions/65ce4b66-4e42-43fb-810e-a7ea9706fb82

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_cc.hex_5a.Thm_GroundTheory_ProfCoh_h1SUnitsToSPic_apply
import Theorems.hex_c5.hex_58.Thm_GroundTheory_ProfCoh_exists_divAbove_eq
import Theorems.hex_bb.hex_6b.Thm_GroundTheory_ProfCoh_sPicMk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsSepClosed Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution {N : ℕ} (hN : N ≠ 0)
    (hNS : ∀ v ∉ S, ((N : ℕ) : 𝓞 F) ∉ v.asIdeal) (c : sPic S) (hc : N • c = 0) :
    ∃ h, h1SUnitsToSPic (Ω := Ω) S h = c := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  rw [← map_nsmul, sPicMk_eq_zero_iff] at hc
  obtain ⟨a, ha⟩ := hc
  obtain ⟨x, hx⟩ := exists_divAbove_eq (Ω := Ω) S hN hNS D a ha
  exact ⟨invariantsToH1 S (sInvariantToInvariants S (Additive.ofMul x)),
    by rw [h1SUnitsToSPic_apply, hx]⟩
end GroundTheory.ProfCoh
