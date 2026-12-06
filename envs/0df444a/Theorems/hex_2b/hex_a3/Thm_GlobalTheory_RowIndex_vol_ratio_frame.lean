-- Prove2me | Theorems.hex_2b.hex_a3.Thm_GlobalTheory_RowIndex_vol_ratio_frame
-- name    : GlobalTheory.RowIndex.vol_ratio_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:21:17.178579+00:00
-- url     : https://prove2.me/theorems/2ba347be-92dc-5e09-9c2a-34455e80c190
-- title:
--   Row Index: vol ratio frame
-- statement:
--   The Row Index construction uses the vol ratio frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L157-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeRatioEqSignatureIndex.lean#L157-L242

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open GlobalTheory.RowLev GlobalTheory.RowLev.Inhab IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
set_option maxHeartbeats 800000

theorem GlobalTheory.RowIndex.vol_ratio_frame {N f k s : ℕ} (hN : N = s + k + 1 + s) (hn : I.n = N) (g : Fin 2 → ℕ)
    (hg : ∀ i, (g i).Prime) (hne : g 0 ≠ g 1) (hrad : ∀ i, (Ideal.span {((g i : ℕ) : 𝓞 I.E)}).IsRadical)
    (hsp : ∀ i (v : HeightOneSpectrum (𝓞 I.E)), ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = g i)
    (hf : 0 < f) (hcard : ∀ i, {v : HeightOneSpectrum (𝓞 I.E) | ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal}.ncard = 2 * f)
    (G : ℕ) (hG : G = g 0 * g 1) (𝔤 : Ideal (IntAf I.F I.E)) (h𝔤 : 𝔤 = Ideal.span {(G : IntAf I.F I.E)})
    (ε : IntAf I.F I.E) (e1 : ε * ε = ε) (e2 : ε * sigI I ε = 0) (e f' : Fin s → I.Lf) (z : I.Lf) (β β' : Fin k → I.Lf)
    (e3 : ∃ y : I.Lf, (1 - ε - sigI I ε) • z = (G : IntAf I.F I.E) • y)
    (g1 : ∀ a c, hI (e a) (e c) ∈ 𝔤 ∧ hI (f' a) (f' c) ∈ 𝔤 ∧ (hI (e a) (f' c) - if a = c then 1 else 0) ∈ 𝔤)
    (g2 : hI z z + 1 ∈ 𝔤) (g3 : ∀ a, hI (e a) z ∈ 𝔤 ∧ hI (f' a) z ∈ 𝔤)
    (g4 : ∀ i, hI z (β i) ∈ 𝔤 ∧ hI z (β' i) ∈ 𝔤 ∧
      ∀ a, hI (e a) (β i) ∈ 𝔤 ∧ hI (f' a) (β i) ∈ 𝔤 ∧ hI (e a) (β' i) ∈ 𝔤 ∧ hI (f' a) (β' i) ∈ 𝔤)
    (g5 : ∀ i j, (hI (β' i) (β j) - if i = j then ε else 0) ∈ 𝔤) (hβ : ∀ i, ε • β i = β i)
    (μf : Measure I.Gf) [μf.IsHaarMeasure] :
    (μf I.Kset).toReal / (μf (K2set I G (fun a => (e a).1) z.1 fun i => (β i).1)).toReal =
      Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 0)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f *
        Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 1)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f := by sorry
