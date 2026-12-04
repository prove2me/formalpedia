-- Prove2me | solution 1 for GlobalTheory.LamF.exists_keyLines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:39:23.988482+00:00
-- url     : https://prove2.me/submissions/8e1361cd-7fde-4a6e-8cb0-e637b6459aa5

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_8c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSecGeneric
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_90.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsModelAtIntegralIffMemLieLat
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
import Definitions.hex_9f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeOfIsLocalModelAtPrimeStatement
import Definitions.hex_c2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDvrModelLieBasisAtPrimeStatement
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealLocalGenOfValuationStatement
import Definitions.hex_46.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDetIdealLocalGenFullLatticeStatement
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KeyLocAtOfIsLocalModelStatement
import Definitions.hex_aa.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAtStatement
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommonDenominatorOfValuationLeOne
import Theorems.hex_94.hex_33.Thm_GlobalTheory_LamF_IsModelAt_rows_span_lieLat
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_LamF_isFibreOf_iff_isPolFibre
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_T_exists_detIdeal_localGen_full_lattice
import Theorems.hex_2a.hex_12.Thm_GlobalTheory_T_exists_dvrModel_lieBasis_at_prime
import Theorems.hex_24.hex_30.Thm_GlobalTheory_T_exists_fractionalIdeal_localGen_of_valuation
import Theorems.hex_7e.hex_ca.Thm_GlobalTheory_T_lieLattice_fg_and_span_eq_top_ringOfIntegers
import Theorems.hex_7d.hex_99.Thm_GlobalTheory_T_lieLattice_of_isLocalModel_at_prime
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_ThetaDegree_exists_isThetaDeg
import Theorems.hex_99.hex_38.Thm_P2M_GlobalTheory_T_exists_pos_keyArchAt__dbd0dffaa467
import Theorems.hex_f0.hex_c4.Thm_P2M_GlobalTheory_T_keyLocAt_of_isLocalModel__74bd68dfb864


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF
namespace GlobalTheory.LamF
theorem _root_.solution : Out.SecTwistSt → ThetaUnifAV → Out.Laws → HomExtDvr → ∀ (K : Type) [Field K] [NumberField K] (A : Out.PolAV (Sp (𝓞 K))) (x : KeyIn K) (φ : x.P.A.left ⟶ A.A.left), IsFibreOf A x (gmap K) φ → ∃ T abelian₂ : MLine K, T.Good ∧ abelian₂.Good ∧ (∀ p, KeyLocAt x T abelian₂ p) ∧ (∀ σ, KeyArchAt x T abelian₂ σ) ∧ ∀ p, ∃ M, IsModelAt A x φ p M ∧ IsLocGen p M.det abelian₂.I := by
  intro hT hU _hL hH K _ _ A x φ hfib
  have hf : IsPolFibre (algebraMap (𝓞 K) K) A x.P φ :=
    (isFibreOf_iff_isPolFibre (𝓞 K) K (algebraMap (𝓞 K) K) A x φ).mp hfib
  let F : GenFib A := GenFib.mk x.P φ hf x.v x.basis
  obtain ⟨hFG, hspan⟩ := GlobalTheory.T.lieLattice_fg_and_span_eq_top_ringOfIntegers K A F
  obtain ⟨IL, hIL0, hIL⟩ := GlobalTheory.T.exists_detIdeal_localGen_full_lattice K x.P.g F.lieLat hFG hspan
  obtain ⟨δ, oa, nth, hloc, -, hsupp, -⟩ :=
    GlobalTheory.ThetaDegree.exists_isThetaDeg hT hU K A F x.g_pos x.rig x.rig_gen x.th x.6
  obtain ⟨IT, hIT0, hIT⟩ := GlobalTheory.T.exists_fractionalIdeal_localGen_of_valuation K oa hsupp
  choose t n ht hn hArch using fun σ => GlobalTheory.T.exists_pos_keyArchAt' hU K x σ
  refine ⟨⟨IT, t⟩, ⟨IL, n⟩, And.intro hIT0 ht, And.intro hIL0 hn, fun p => ?_,
    fun σ => hArch σ _ _ rfl rfl, fun p => ?_⟩
  · obtain ⟨a, M, hM, hva⟩ := hloc p
    have hrows := GlobalTheory.T.lieLattice_of_isLocalModel_at_prime hH K A F x.g_pos x.rig x.rig_gen x.th x.6 p a M hM
    exact GlobalTheory.T.keyLocAt_of_isLocalModel' K x ⟨IT, t⟩ ⟨IL, n⟩ p a M hM (hIT p a hva) (hIL p M hrows.1 hrows.2)
  · obtain ⟨M, hM⟩ := GlobalTheory.T.exists_dvrModel_lieBasis_at_prime hT K A x φ hfib p
    have hrows := hM.rows_span_lieLat hf
    exact ⟨M, hM, hIL p M hrows.1 hrows.2⟩
end GlobalTheory.LamF
