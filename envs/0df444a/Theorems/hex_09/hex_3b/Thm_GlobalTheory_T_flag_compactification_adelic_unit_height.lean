-- Prove2me | Theorems.hex_09.hex_3b.Thm_GlobalTheory_T_flag_compactification_adelic_unit_height
-- name    : GlobalTheory.T.flag_compactification_adelic_unit_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:10:00.631284+00:00
-- url     : https://prove2.me/theorems/093b541b-6be8-5e94-8a58-dd02b1ce44e5
-- title:
--   T: flag compactification adelic unit height
-- statement:
--   The T construction uses the flag compactification adelic unit height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationAdelicUnitHeightStatement.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationAdelicUnitHeightStatement.lean#L9-L20

import Mathlib
import Definitions.hex_b9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationAdelicUnitHeight
import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_b6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationAdelicUnitHeightStatement
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_compactification_adelic_unit_height : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
    {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : GlobalTheory.ShFam.FlagCpt Z e) {C : CxSt F} (hm : Mets Y C)
    (a : ℕ → Bool) (R : Option ℝ) (g : ℕ) (p : ℕ), p.Prime →
    (∀ (k : Fin g) x, UnitAt x (genAt (adlOf Y hm (wholeSym a R (Sum.inr k : Fin g ⊕ Fin g))).D x *
      genAt (adlOf Y hm (wholeSym a R (Sum.inl (Fin.rev k) : Fin g ⊕ Fin g))).D x)) ∧
    ∀ (k : Fin g) v, resP v = p → ∀ (ε : Ext v) (y : AlgPt Y.Y),
      (adlOf Y hm (wholeSym a R (Sum.inr k : Fin g ⊕ Fin g))).lg v ε y =
        -(adlOf Y hm (wholeSym a R (Sum.inl (Fin.rev k) : Fin g ⊕ Fin g))).lg v ε y +
        Real.log (ε.w (GlobalTheory.TrueGeo.valAt y.1 (genAt (adlOf Y hm (wholeSym a R (Sum.inr k : Fin g ⊕ Fin g))).D (below y.1) *
          genAt (adlOf Y hm (wholeSym a R (Sum.inl (Fin.rev k) : Fin g ⊕ Fin g))).D (below y.1)))) := by sorry
