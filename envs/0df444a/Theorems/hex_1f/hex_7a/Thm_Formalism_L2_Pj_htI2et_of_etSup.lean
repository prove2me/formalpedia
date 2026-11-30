-- Prove2me | Theorems.hex_1f.hex_7a.Thm_Formalism_L2_Pj_htI2et_of_etSup
-- name    : Formalism.L2.Pj.htI2et_of_etSup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:28.155613+00:00
-- url     : https://prove2.me/theorems/1f7a86b5-c1c3-53e4-8c1b-fa71a42e0f5f
-- title:
--   Pj: ht I2et of et Sup
-- statement:
--   The Pj construction uses the ht I2et of et Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SupNDataOfNonneg.lean#L152-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SupNDataOfNonneg.lean#L152-L173

import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (hL : LawsP T)
variable (j : ℕ) [IsCMField D.host.E] [Fintype (Comp (T.Q.Xo j) T.Q.c)]

theorem Formalism.L2.Pj.htI2et_of_etSup (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (δ : ∀ Z : Comp (T.Q.Xo j) T.Q.c, AddValuation (Om Z) (WithTop ℤ) → Ix (T.Q.Dw j) → ℤ)
    (fn : ∀ σ : T.Q.c.F →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt σ) → Ix (T.Q.Dw j) → ℝ)
    (yP : ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∀ P : Om Z →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt (sgOf P)))
    (Dd N Tn g0 : ℕ) (cc : ℝ) (uL uF uka ude uta1 uta2 : WtR D.host.E)
    (wR : Fin (N + 1) → Rul (T.Q.Xo j) T.Q.c) (jc : Comp (T.Q.Xo j) T.Q.c → Fin (N + 1))
    (np : ℕ) (thpR : Fin np → Rul (T.Q.Xo j) T.Q.c) (n0 : ℕ) (th0R : Fin n0 → Rul (T.Q.Xo j) T.Q.c) (uF0 : WtR D.host.E)
    (nk : ℕ) (thkR : Fin nk → Rul (T.Q.Xo j) T.Q.c) (MR : Set (Rul (T.Q.Xo j) T.Q.c)) (ta1R ta2R : Rul (T.Q.Xo j) T.Q.c)
    (nu : IsDedekindDomain.HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ)
    (ip : (T.Q.c.F →+* ℂ) → (∀ Z : Comp (T.Q.Xo j) T.Q.c, AC Z) → (∀ Z : Comp (T.Q.Xo j) T.Q.c, AC Z) → ℂ)
    (wsize : WTZ D.host.E → ℝ) (DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r : ℝ) (i : ℕ) (η : (recB hL.toLawsCore).Cusp j (wEt D j i)) (P : ℝ)
    (hsup : EtSup hL j i η P) (htie : SupTieEt hL (dataOf hG δ fn yP Dd N Tn i g0 cc uL uF uka ude (wtA (wEt D j i), (wEt D j i).n) uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR η.1 ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r) j i η) (hP : P ≤ Pet) (hP0 : 0 ≤ Pet) :
    (dataOf hG δ fn yP Dd N Tn i g0 cc uL uF uka ude (wtA (wEt D j i), (wEt D j i).n) uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR η.1 ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r).HeightIntegralEstimateTrivialPlace := by sorry
