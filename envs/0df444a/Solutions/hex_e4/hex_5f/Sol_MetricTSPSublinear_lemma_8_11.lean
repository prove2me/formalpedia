-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:51.859713+00:00
-- url     : https://prove2.me/submissions/3675d848-3ae8-4f8c-a4bc-22638b1750eb

import Definitions.hex_ff.hex_dc.Def_MTSPR_S8Y

open scoped Classical

theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (Fr : MTSPS8.Frags I Co) (pr : MTSPS8.Par) {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (dec : Ω → MTSPS8.CellDec Co) {δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ)
    (hok : MTSPS8.ParOK Co pr δ) (t : ∀ ω, (dec ω).FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t ω j x) :
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P) -
        8 * (I.M - Cm.wTot) - I.M / pr.lam - 9 * n * pr.σ -
        3 * n * Co.r * (6 * pr.lam * Co.r / pr.ℓ + δ) ≤
      MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).AP Fr pr (t ω) P - 2 * (dec ω).tauP Fr pr (t ω) P)) := by
  exact MTSPS8.lemma_8_11_model_final Cm Fr pr dec hPD hok t ht hopt
