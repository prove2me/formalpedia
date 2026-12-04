-- Prove2me | solution 1 for GlobalTheory.ArtinTransfer.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:10.702618+00:00
-- url     : https://prove2.me/submissions/dbc01e7e-683b-4847-ba20-92334b398465

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtension
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_8b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferEqOfIsOpenKer
import Theorems.hex_cd.hex_54.Thm_GlobalTheory_ArtinTransfer_ideleMap_mem_infConn
import Theorems.hex_07.hex_7d.Thm_Formalism_L2_Host_Frame_galOf
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_8a.hex_bd.Thm_UpperTheory_V_Base_range_galEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.ArtinTransfer
open scoped Pointwise
open UpperTheory.V.Base (galOf galEmb galEmbTop range_galEmb galEmb_mem)
open Formalism.L2.Host (IsUnitAt IsUnifAt aboveF)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap finiteCompletionMap infiniteAdeleMap)
variable {K L Ω B : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [CommGroup B]
variable [Algebra K L]
namespace GlobalTheory.ArtinTransfer
theorem _root_.solution [TopologicalSpace B] [T1Space B] {artK : Ideles K →* Gab K Ω} {artL : Ideles L →* Gab L Ω}
    (hK : IsGlobalArtin artK) (hL : IsGlobalArtin artL) (μ : Gab L Ω →* B) (hμ : Continuous μ) :
    ∃ ν : G K Ω →* B, Continuous ν ∧ ∀ (x : Ideles K) (σ : G K Ω), artK x = toAb K Ω σ →
      ν σ = μ (artL (ideleMap K L x)) := by
  let ψ : Ideles K →* B := μ.comp (artL.comp (ideleMap K L))
  have hψ : Continuous ψ := hμ.comp (hL.quot.continuous.comp (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.continuous_ideleMap K L))
  have hk : ∀ z ∈ (diagUnits L).range ⊔ infConn L, μ (artL z) = 1 := fun z hz => by
    have : z ∈ artL.ker := hL.ker ▸ Subgroup.le_topologicalClosure _ hz
    rw [MonoidHom.mem_ker.1 this, map_one]
  have hle : artK.ker ≤ ψ.ker := by
    rw [hK.ker]
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact hk _ (Subgroup.mem_sup_left ⟨_, (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap_principalIdele K L k).symm⟩)
    · intro y hy
      exact hk _ (Subgroup.mem_sup_right (ideleMap_mem_infConn K L hy))
    · exact isClosed_singleton.preimage hψ
  let f : Gab K Ω →* B := artK.liftOfSurjective hK.quot.surjective ⟨ψ, hle⟩
  have hf : ∀ x, f (artK x) = ψ x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply artK _ _ ⟨ψ, hle⟩ x
  have hc : Continuous f := by
    rw [hK.quot.isQuotientMap.continuous_iff]
    exact hψ.congr fun x => (hf x).symm
  refine ⟨f.comp (toAb K Ω), hc.comp continuous_quot_mk, fun x σ h => ?_⟩
  rw [MonoidHom.comp_apply, ← h, hf]
  rfl
end GlobalTheory.ArtinTransfer
