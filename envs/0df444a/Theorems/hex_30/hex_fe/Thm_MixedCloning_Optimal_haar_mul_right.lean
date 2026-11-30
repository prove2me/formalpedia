-- Prove2me | Theorems.hex_30.hex_fe.Thm_MixedCloning_Optimal_haar_mul_right
-- name    : MixedCloning.Optimal.haar_mul_right
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:03.312339+00:00
-- url     : https://prove2.me/theorems/30fe3a64-89e5-4846-838d-05f26fdd89e4
-- title:
--   Right invariance of the normalized Haar integral on U(d)
-- statement:
--   Let $\mu_d$ be the normalized Haar measure on the unitary group $U(d)$. For every function $f:U(d)\to E$ into a real normed space and every $V\in U(d)$,
--
--   $$\int_{U(d)} f(UV)\,d\mu_d(U)=\int_{U(d)} f(U)\,d\mu_d(U).$$
--
--   Compact groups are unimodular; this right invariance is used repeatedly in the proof of Lemma 22 ("we use the right-invariance of the Haar measure").
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; proof of Lemma 22, p. 24.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem haar_mul_right (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    ∫ U, f (U * V) ∂haar d = ∫ U, f U ∂haar d := by sorry

end MixedCloning.Optimal
