-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.swapLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:14.048651+00:00
-- url     : https://prove2.me/submissions/0da44322-3294-4879-993f-6edc1aec52d1

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_47.hex_9d.Thm_GlobalTheory_Mem_Col2_Reside_fLoc_killed
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_Mem_Col2_Reside_stab_eq
import Theorems.hex_6e.hex_55.Thm_Formalism_L2_Col_BasePi_over_unique
import Theorems.hex_e9.hex_e4.Thm_Formalism_L2_Col_fLoc_L
import Theorems.hex_0d.hex_03.Thm_Formalism_L2_Col_fLoc_natCast_smul_eq_zero_of_dvd
import Theorems.hex_48.hex_19.Thm_Formalism_L2_Col_fLoc_ne
import Theorems.hex_b8.hex_be.Thm_Formalism_L2_Col_fMod_card
import Theorems.hex_78.hex_93.Thm_Formalism_L2_Col_mem_plUnder_iff_norm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution [StarRing E] (hc : Formalism.BasicNotions.CMData F E) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (hB : BasePi ST π)
    (hT : T.Prime) (hTπ : π * cO E π = (T : 𝓞 E)) (hST : ∀ P : Pl E, P ∈ ST ↔ π ∈ P.asIdeal)
    (hcard : ∀ P ∈ ST, Nat.card (𝓞 E ⧸ P.asIdeal) = T) {J : Matrix (Fin n) (Fin n) E} (hJ : J = 1)
    (S : StepLevel F E hc.sig J T f bad) (hLb : S.Lb = baseLb E n ST) :
    ∃ hl : SwapLaws S (baseKer E n ST), FunKilled (swap S _ hl) π := by
  subst hJ
  rcases S with ⟨Lb, _, _, _, _, _, Uloc, _, _, _, fM, fT, ne, tor, card, lat, UT, _, _, _, _, _, _⟩
  obtain rfl : Lb = baseLb E n ST := hLb
  refine ⟨⟨fun v h => fLoc_ne hc n v hB ((mem_plUnder_iff_norm hc hST T hTπ v).2 h), fun v _ x => fLoc_natCast_smul_eq_zero_of_dvd hc n v hB T ⟨cO E π, hTπ.symm⟩ x,
    fun v h => ?_, fun v _ x hx => fLoc_L hc n v x hx, fun v h => ?_⟩, fun v h t t' e => ?_⟩
  · obtain ⟨P, hP, hov⟩ := (mem_plUnder_iff_norm hc hST T hTπ v).2 h
    exact (fMod_card hc n v hB hP hov (hB.over_unique hc hP hov)).trans (hcard P hP)
  · obtain ⟨P, hP, hov⟩ := (mem_plUnder_iff_norm hc hST T hTπ v).2 h
    exact (UT v h).trans (stab_eq hc n v hB (fT v h) (lat v h) hT hTπ (card v h) (ne v h) hP hov (hcard P hP))
  · exact fLoc_killed hc n v hB t t' e
end GlobalTheory.Mem.Col2.Reside
