-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.Pick.valAt_zero_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:16:26.525235+00:00
-- url     : https://prove2.me/submissions/e9275715-fb9b-4d94-8333-c5690f2a423c

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_f7.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBound
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b4.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsIndepOfSat
import Definitions.hex_c0.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlag
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.Pick
namespace GlobalTheory.CompanionTheory.Ar.RootHt.Pick
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {L : Type} [Field L] [CharZero L]
    (hg : IsCptGen ξ) (z : Sp L ⟶ X) (h : genPt ξ ⤳ centre z) {m : ℕ} (hm : 0 < m) {a κ : Ω}
    (ha : a ∈ regAt ξ ⟨centre z, h⟩) (hκ : κ ∈ regAt ξ ⟨centre z, h⟩) (hκi : κ⁻¹ ∈ regAt ξ ⟨centre z, h⟩) (hκ0 : κ ≠ 0)
    (hv : ValAt ξ z ((m : Ω) * a * κ) 0) : ValAt ξ z a 0 := by
  obtain ⟨ga, hga⟩ : ∃ g : X.presheaf.stalk (centre z), genMap ξ ⟨centre z, h⟩ g = a := ha
  obtain ⟨gk, hgk⟩ : ∃ g : X.presheaf.stalk (centre z), genMap ξ ⟨centre z, h⟩ g = κ := hκ
  obtain ⟨gi, hgi⟩ : ∃ g : X.presheaf.stalk (centre z), genMap ξ ⟨centre z, h⟩ g = κ⁻¹ := hκi
  obtain ⟨_, gt, hgt, hgt0⟩ := hv
  replace hgt0 : valMap z gt = 0 := hgt0
  have e1 : gt = (m : X.presheaf.stalk (centre z)) * ga * gk := by
    apply hg.inj ⟨centre z, h⟩
    rw [hgt, map_mul, map_mul, map_natCast, hga, hgk]
  have e2 : gk * gi = 1 := by
    apply hg.inj ⟨centre z, h⟩
    rw [map_mul, map_one, hgk, hgi, mul_inv_cancel₀ hκ0]
  have e3 : valMap z gk * valMap z gi = 1 := by rw [← map_mul, e2, map_one]
  have e4 : valMap z gk ≠ 0 := left_ne_zero_of_mul_eq_one e3
  have e5 : valMap z ga = 0 := by
    rw [e1, map_mul, map_mul, map_natCast] at hgt0
    have hm' : (m : L) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    simpa [hm', e4] using hgt0
  exact ⟨h, ga, hga, e5⟩
end GlobalTheory.CompanionTheory.Ar.RootHt.Pick
