-- Prove2me | Theorems.hex_1b.hex_fc.Thm_Formalism_L2_Col_tam_dnL
-- name    : Formalism.L2.Col.tam_dnL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:41:29.981326+00:00
-- url     : https://prove2.me/theorems/1bfcacbd-a2df-5110-9fdd-f3cb4d2fe1e5
-- title:
--   Col: tam dn L
-- statement:
--   The Col construction uses the tam dn L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L161-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L161-L177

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {ST SG : Finset (Pl E)}
include hc

theorem Formalism.L2.Col.tam_dnL {v : HeightOneSpectrum (𝓞 F)} (d : DecoSet E n ST SG) (P : ST) (hov : IsOver v P.1) (hP : MoveHyp ST SG P)
    {a : 𝓞 E} (ha : SepElt ST a) (g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (d.lk P)) (hg : g ≠ 0) :
    Deco.SameOff ST SG v d.1 (d.dnL P g).1 ∧
      localization₂ P.1.asIdeal (d.dnL P g).1.Lsh = localization₂ P.1.asIdeal d.1.L ∧
      (∀ y, (d.dnL P g).1.f P y = modP.ext P.1 (d.1.kerAt P) g y) ∧
      ∀ P' : ST, P' ≠ P → (d.dnL P g).1.f P' = d.1.f P' := by sorry
