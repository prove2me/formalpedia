-- Prove2me | solution 1 for Formalism.L2.DIV.LvlTie.eC_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:51.243343+00:00
-- url     : https://prove2.me/submissions/e1382088-6331-4564-a1b3-11cb2ac4f5bc

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Theorems.hex_cc.hex_6b.Thm_Formalism_L2_DIV_res_unique
import Theorems.hex_e3.hex_cf.Thm_Formalism_L2_DIV_LvlTie_eC_eq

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
variable {D : Formalism.BasicNotions.D7} {G : Type} [Group G] {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G}
  {ψs : Ps →* D.what₂.LLˣ} {eG : G ≃* Formalism.BasicNotions.G0g D.nd} {Pg : Finset (Pl D.host.E)}
  {pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg} {res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1)}
  {ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL} {eC : G ≃* G0 Pg D.R.r}
namespace Formalism.L2.DIV
namespace LvlTie
theorem _root_.solution {res' : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1)}
    {ψ' : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL} {eC' : G ≃* G0 Pg D.R.r}
    (h : LvlTie D P0 ψ0 Ps ψs eG Pg pl res ψ eC) (h' : LvlTie D P0 ψ0 Ps ψs eG Pg pl res' ψ' eC') : eC = eC' := by
  refine MulEquiv.ext fun g => funext fun PP => ?_
  obtain ⟨kv, rfl⟩ := pl.surjective PP
  rw [LvlTie.eC_eq h g kv, LvlTie.eC_eq h' g kv, res_unique (res kv) (res' kv)]
end LvlTie
end Formalism.L2.DIV
