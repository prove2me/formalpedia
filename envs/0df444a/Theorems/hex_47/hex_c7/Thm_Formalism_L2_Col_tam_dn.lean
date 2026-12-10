-- Prove2me | Theorems.hex_47.hex_c7.Thm_Formalism_L2_Col_tam_dn
-- name    : Formalism.L2.Col.tam_dn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:41:37.159329+00:00
-- url     : https://prove2.me/theorems/47c78b23-d438-5ce1-8d1b-f5928a056b53
-- title:
--   Col: tam dn
-- statement:
--   The Col construction uses the tam dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L290-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L290-L325

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (i : ℕ)
variable (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L)
include hX
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.tam_dn (P : Pr.vT u) (c : StCl W Λ u i) (g : Module.Dual (𝓞 X.E ⧸ P.1.asIdeal) ((tudR W Λ u i c).lk P)) (hg : g ≠ 0) :
    SameOffC (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal))
        (Formalism.L2.Forms.mulLat (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dnL P g))).1.1 (Q.lat (tudDn W Λ u i P c g))) (Q.lat c) ∧
      Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal))
                (Formalism.L2.Forms.mulLat (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dnL P g))).1.1
                  (dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tudDn W Λ u i P c g)))) =
        Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal)) (Q.lat c) ∧
      (∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tudDn W Λ u i P c g))))
        (hx : (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dnL P g))).1.1 *ᵥ x.1 ∈
          Q.lat c ⊔ RingHom.ker (Ideal.Quotient.mk P.1.asIdeal) • dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tudDn W Λ u i P c g)).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P (tudDn W Λ u i P c g) x) =
          g (tiePrk hc hPr σ₀ u (tudR W Λ u i) Q P c (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal)) Ideal.mk_ker ⟨_, hx⟩)) ∧
      ∀ P' : Pr.vT u, P' ≠ P → ∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tudDn W Λ u i P c g))))
        (hx : (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dnL P g))).1.1 *ᵥ x.1 ∈ dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tudDn W Λ u i P c g)).fv P' (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P' (tudDn W Λ u i P c g) x) =
          (tudR W Λ u i c).fv P' (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P' c ⟨_, hx⟩) := by sorry
