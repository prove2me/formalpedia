-- Prove2me | Theorems.hex_0c.hex_b7.Thm_Formalism_L2_Col_vdil_decoRaw_mul
-- name    : Formalism.L2.Col.vdil_decoRaw_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:45:07.342366+00:00
-- url     : https://prove2.me/theorems/0cb7fa42-791b-55d0-810c-76e136abbf55
-- title:
--   Col: vdil deco Raw mul
-- statement:
--   The Col construction uses the vdil deco Raw mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L18-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L18-L65

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.vdil_decoRaw_mul (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)}
    (hk : k ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) (c : DiaG E ST)
    (hrow : ∀ (P : ST) (j : Fin n), ((redAt (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) P.1 ⟨k, hk⟩ : GL (Fin n) (kP P.1)) :
      Matrix (Fin n) (Fin n) (kP P.1)) (lastIdx n) j = if j = lastIdx n then (c P).1 else 0)
    (hSG : ∀ w : SG, redAt (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 ⟨k, hk⟩ = 1) :
    decoRaw ST SG (x * k⁻¹) = (decoRaw ST SG x).dia c := by sorry
