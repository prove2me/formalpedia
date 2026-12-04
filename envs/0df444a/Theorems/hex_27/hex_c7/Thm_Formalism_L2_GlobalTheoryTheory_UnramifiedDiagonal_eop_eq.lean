-- Prove2me | Theorems.hex_27.hex_c7.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_eop_eq
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.eop_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:56:55.618365+00:00
-- url     : https://prove2.me/theorems/27c7fc3c-0c9f-5aa7-92fc-01112d8bf0a7
-- title:
--   Unramified Diagonal: eop eq
-- statement:
--   The Unramified Diagonal construction uses the eop eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/TrpDia.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/TrpDia.lean#L14-L32

import Definitions.hex_ea.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
import Definitions.hex_18.hex_14.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_TrpDia
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.eop_eq (T : Forms0 D u) (v : (D.mem u).A.vT) (ψ : Fn D u 0)
    {g : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → Fr D 0 (Nat.zero_le _) → ℂ}
    (hg : g ∈ AdFun T.cls0.lev (embT D))
    (hψ : ∀ c, ψ c = fun s => g (T.cls0.y c) (T.val0.eY s))
    (c : (D.mem u).C.cls 0)
    (Mv : {x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) // x ≠ 0} →
      UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hMv : ∀ x, IsDnMvF T v c x.1 (Mv x)) :
    Eop D u 0 v ψ c = fun s => ∑ x, g (T.cls0.y c * Mv x) (T.val0.eY s) := by sorry
