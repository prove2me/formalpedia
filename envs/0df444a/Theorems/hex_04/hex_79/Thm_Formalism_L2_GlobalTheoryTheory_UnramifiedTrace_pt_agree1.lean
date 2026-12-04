-- Prove2me | Theorems.hex_04.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_pt_agree1
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.pt_agree1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:26:14.563544+00:00
-- url     : https://prove2.me/theorems/047990e2-f000-52bb-8760-79e4b5eb48c8
-- title:
--   Unramified Trace: pt agree1
-- statement:
--   The Unramified Trace construction uses the pt agree1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatticeOne.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatticeOne.lean#L24-L48

import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
import Definitions.hex_d6.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatticeOne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.pt_agree1 (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0)
    (w1 : Fin (D.R.N 0) → D.host.E) (s1 : 𝓞 D.host.E)
    (hz1 : s1 • w1 ∈ Lk T.atT 0 (Nat.zero_le _) v c) (hs1 : s1 ∉ T.atT.Pv v) (y : (D.fm u).lk 0 v c)
    (hy1 : T.lv0.prk v c ⟨_, hz1⟩ = T.atT.res v s1 • y)
    (g1 g3 : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c)) (h1 : g1 y = 1) (h3 : g3 y = 1) :
    ∀ l ∈ clsCrd D u 0 (Nat.zero_le _) c, ∀ (e : 𝓞 D.host.E)
      (hY : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • l + e • w1 ∈ Lk T.atT 0 (Nat.zero_le _) v c),
      g1 (T.lv0.prk v c ⟨_, hY⟩) = g3 (T.lv0.prk v c ⟨_, hY⟩) := by sorry
