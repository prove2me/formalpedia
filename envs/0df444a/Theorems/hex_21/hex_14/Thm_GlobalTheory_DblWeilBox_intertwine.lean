-- Prove2me | Theorems.hex_21.hex_14.Thm_GlobalTheory_DblWeilBox_intertwine
-- name    : GlobalTheory.DblWeilBox.intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:57:59.772243+00:00
-- url     : https://prove2.me/theorems/21148d35-4fe6-5876-827f-38e9d9d557b7
-- title:
--   Dbl Weil Box: intertwine
-- statement:
--   The Dbl Weil Box construction uses the intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeMeasure.lean#L81-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeMeasure.lean#L81-L195

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
import Definitions.hex_ed.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalIn
import Definitions.hex_70.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryCharacterTrivialOfSiegel
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_f6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeMeasure
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblWeilBox
open GlobalTheory.WeilSchrodinger.DblTarget
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblWeilBox.intertwine (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) {a b : ℕ} (JA : Matrix (Fin a) (Fin a) E)
    (JB : Matrix (Fin b) (Fin b) E) (ε : ℤˣ) (hJ : ∀ i j, σ (JB j i) = ((ε : ℤ) : E) * JB i j) (hdet : JB.det ≠ 0)
    (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) {κ κ₂ ι : Type} [Fintype κ] [Fintype κ₂] [Fintype ι] [DecidableEq ι]
    {d : Darboux (symp (cA σ) (-1) (incM F JA) (incM F JB)) κ}
    {dd : Darboux (symp (cA σ) (-1) (incM F JA) (WeilM.dbl (incM F JB))) (κ ⊕ κ)}
    (hdd : IsDblCoord (cA σ) (-1) (incM F JA) (incM F JB) d dd) {χ : Chr F E}
    {omd : UG (cA σ) (WeilM.dbl (incM F JB)) →* Module.End ℂ ((κ ⊕ κ → AF F) → ℂ)}
    (hS : IsUSplitting (adeleClass F) ψ dd (actB (cA σ)) omd)
    (hR : SiegelRule (cA σ) (adeleClass F) ψ (-1) (incM F JA) (WeilM.dbl (incM F JB)) dd χ (diagCols (Fin b)) omd)
    (f : Fin b ⊕ Fin b ≃ ι) {J₂ : Matrix ι ι (AE F E)} (hJ₂ : Matrix.reindex f f (WeilM.dbl (incM F JB)) = J₂)
    {co : Darboux (symp (cA σ) (-1) (incM F JA) J₂) κ₂}
    (hΔ : ∀ u : Matrix (Fin a) ι (AE F E), (∀ i, u i ∈ diagSub (AE F E) f) → (co.e u).1 = 0)
    {om₂ : UG (cA σ) J₂ →* Module.End ℂ ((κ₂ → AF F) → ℂ)}
    (h₂ : IsUWeilB (cA σ) (adeleClass F) ψ (-1) (incM F JA) J₂ co χ om₂)
    (e : ((κ ⊕ κ → AF F) → ℂ) →ₗ[ℂ] ((κ₂ → AF F) → ℂ))
    (he : ∀ Ψ ∈ schA F (κ ⊕ κ), e Ψ ∈ schA F κ₂) {Ψ₀ : (κ ⊕ κ → AF F) → ℂ} (hΨ₀ : Ψ₀ ∈ schA F (κ ⊕ κ)) (h0 : e Ψ₀ 0 ≠ 0)
    (hadm : ∀ l ∈ (adeleClass F).adm κ₂, l ∘ₗ e ∈ (adeleClass F).adm (κ ⊕ κ))
    (hi : ∀ u : Matrix (Fin a) ι (AE F E), ∀ Ψ ∈ schA F (κ ⊕ κ), e (dd.rho ψ (u.submatrix id f) Ψ) = co.rho ψ u (e Ψ)) :
    ∀ p, ∀ Ψ ∈ schA F (κ ⊕ κ), om₂ (ugReindex f hJ₂ p) (e Ψ) = e (omd p Ψ) := by sorry
