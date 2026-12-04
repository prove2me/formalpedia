-- Prove2me | Theorems.hex_46.hex_a4.Thm_Formalism_L2_Col_til_tmv_decoRaw
-- name    : Formalism.L2.Col.til_tmv_decoRaw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:11.612765+00:00
-- url     : https://prove2.me/theorems/46a412ba-0564-5f56-9492-05993bfc5590
-- title:
--   Col: til tmv deco Raw
-- statement:
--   The Col construction uses the til tmv deco Raw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L348-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L348-L384

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.til_tmv_decoRaw (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {pi : 𝓞 E} (c : DiaG E ST)
    (hcP : ∀ P : ST, ((c P : (𝓞 E ⧸ P.1.asIdeal)ˣ) : 𝓞 E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal (cO E pi))
    (hw : ∀ w : SG, pi - 1 ∈ w.1.asIdeal) :
    (decoRaw ST SG (padA F E n y)).dia c = (decoRaw (∅ : Finset (Pl E)) SG y).til (ST := ST) pi := by sorry
