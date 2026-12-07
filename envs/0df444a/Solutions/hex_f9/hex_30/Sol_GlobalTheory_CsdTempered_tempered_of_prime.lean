-- Prove2me | solution 1 for GlobalTheory.CsdTempered.tempered_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:19.365928+00:00
-- url     : https://prove2.me/submissions/160c10a1-a485-4b4a-a8ae-4c0a9766115c

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_49.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiTempered_ce47a9e481d5e65e
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_c8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisWeightEqDimSubOneStatement
import Definitions.hex_aa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentTempered
import Theorems.hex_7a.hex_ec.Thm_GlobalTheory_CsdTempered_hasInfChar_of_isRegAlg
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_76.hex_8a.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_tempered_wdOf
import Theorems.hex_3f.hex_8b.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_wdOf_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_Published_GaloisRepOfPolarizedCuspidal_of_isCsd
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_93.hex_da.Thm_GlobalTheory_T_galois_weight_eq_dim_sub_one
import Theorems.hex_37.hex_90.Thm_GlobalTheory_WeilDeligne_WD_lpTw_add
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_WeilDeligne_WD_lpTw_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CsdTempered
namespace GlobalTheory.CsdTempered
theorem _root_.solution (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) {E Ω : Type} [Field E] [NumberField E]
    [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {a : ℕ} (ha : 2 ≤ a) {π : CuspSub E a}
    (hr : (CG.mk π).IsRegAlg) (hc : π.IsCsd) {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
    (h : IsPlaceOver A w) {rc : IrrGL (w.adicCompletion E) → WD h} (hrc : IsRec h rc)
    {σ : SmIrr (GL (Fin a) (w.adicCompletion E))} (hσ : π.IsLocComp w σ) (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) :
    (rc (IrrGL.of σ.ρ σ.smooth σ.irred)).tempered := by
  have ha1 : 1 ≤ a := by omega
  obtain ⟨r, wt, HT, H⟩ := hG.of_isCsd Ω ι ha1 hr hc
  have hwt := GlobalTheory.T.galois_weight_eq_dim_sub_one E Ω l ι a ha1 π _ r wt HT (hasInfChar_of_isRegAlg ha hr) hc H
  have h1 := H.tempered_wdOf hl h
  rw [H.wdOf_eq hl hrc hσ, WD.lpTw_add, hwt,
    show (1 - (a : ℝ)) / 2 + ((((a : ℤ) - 1 : ℤ) : ℝ)) / 2 = 0 by push_cast; ring, WD.lpTw_zero] at h1
  exact h1
end GlobalTheory.CsdTempered
