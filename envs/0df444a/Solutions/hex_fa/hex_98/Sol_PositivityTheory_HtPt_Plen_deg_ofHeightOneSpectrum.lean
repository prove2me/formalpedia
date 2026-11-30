-- Prove2me | solution 1 for PositivityTheory.HtPt.Plen.deg_ofHeightOneSpectrum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:47:59.635721+00:00
-- url     : https://prove2.me/submissions/54887368-ee31-4f29-9a0d-0eeec926be3a

import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_a9.hex_1f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PlenPlaces
import Theorems.hex_d7.hex_cb.Thm_PositivityTheory_HtPt_Plen_deg_eq_of_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing IsDedekindDomain GroundTheory.Heights₂.Heights
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
omit [IsFunctionField k K]
namespace PositivityTheory.HtPt.Plen
theorem _root_.solution (B : Type) [CommRing B] [IsDedekindDomain B] [Algebra B K]
    [IsFractionRing B K] [Algebra k B] [IsScalarTower k B K]
    (hk : ∀ c : k, algebraMap k K c ∈ (algebraMap B K).range) (P : HeightOneSpectrum B) :
    (Place.ofHeightOneSpectrum B hk P).deg = Module.finrank k (B ⧸ P.asIdeal) := by
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  have hv : ∀ b : B, algebraMap B K b ∈ (Place.ofHeightOneSpectrum B hk P).ring :=
    Place.algebraMap_mem_ofHeightOneSpectrum B hk P
  have hres : ∀ b : B, resHom B (Place.ofHeightOneSpectrum B hk P) hv b =
      IsLocalRing.residue _ (algebraMap B (HeightOneSpectrum.valuationSubringAtPrime K P) b) :=
    fun b => rfl
  have hp : ∀ b, b ∈ P.asIdeal ↔ resHom B (Place.ofHeightOneSpectrum B hk P) hv b = 0 := by
    intro b
    rw [hres, IsLocalRing.residue_eq_zero_iff, ← Ideal.mem_under,
      IsLocalization.AtPrime.under_maximalIdeal (HeightOneSpectrum.valuationSubringAtPrime K P)
        P.asIdeal]
  have hs : Function.Surjective (resHom B (Place.ofHeightOneSpectrum B hk P) hv) := by
    intro y
    obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨x, hx⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
      (HeightOneSpectrum.valuationSubringAtPrime K P)).surjective (Ideal.Quotient.mk _ o)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨b, ?_⟩
    rw [hres]
    rw [IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk] at hx
    exact hx
  exact deg_eq_of_surjective B (Place.ofHeightOneSpectrum B hk P) hv P.asIdeal hp hs
end PositivityTheory.HtPt.Plen
