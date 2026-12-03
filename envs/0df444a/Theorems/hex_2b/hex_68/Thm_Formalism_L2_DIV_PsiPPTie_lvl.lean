-- Prove2me | Theorems.hex_2b.hex_68.Thm_Formalism_L2_DIV_PsiPPTie_lvl
-- name    : Formalism.L2.DIV.PsiPPTie.lvl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:23.545252+00:00
-- url     : https://prove2.me/theorems/2b684f5f-d5fc-5a34-97fe-95adfb4adb1f
-- title:
--   Psi PPTie: lvl
-- statement:
--   The Psi PPTie construction uses the lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L206-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L206-L213

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7) {G : Type} [Group G]
variable {D}

theorem Formalism.L2.DIV.PsiPPTie.lvl {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ}
    {eG : G ≃* Formalism.BasicNotions.G0g D.nd} (h : PsiPPTie D P0 ψ0 Ps ψs eG) :
    ∃ (Pg : Finset (Pl D.host.E)) (pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg)
      (res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1))
      (ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL) (eC : G ≃* G0 Pg D.R.r),
      LvlTie D P0 ψ0 Ps ψs eG Pg pl res ψ eC := by sorry
