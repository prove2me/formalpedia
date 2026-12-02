-- Prove2me | Theorems.hex_32.hex_87.Thm_CrystallineSemistableComparison_Onto_FormNaturality_ev_mor
-- name    : CrystallineSemistableComparison.Onto.FormNaturality.ev_mor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:31.158179+00:00
-- url     : https://prove2.me/theorems/3287ddc6-699e-5303-9a21-961b94f206f4
-- title:
--   Form Naturality: ev mor
-- statement:
--   The Form Naturality construction uses the ev mor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L29-L39

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_2a.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.FormNaturality
variable {K : Type} [Field K] {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)}
  {q : Y ⟶ Spec (CommRingCat.of K)}

theorem CrystallineSemistableComparison.Onto.FormNaturality.ev_mor (u : Y ⟶ Z) (hu : u ≫ p = q) {V : Z.Opens} {V' : Y.Opens} (hV : V' ≤ u ⁻¹ᵁ V)
    (T : Thick (smFun Y q)) (hT : inU q V' T) (hT' : inU p V ((smS u hu).G.obj T)) (g : Γ(Z, V)) :
    ev (γ := dividedPowersBot K) (p := 0) (q := p) (κ := Ideal.Quotient.mk ⊥) ((smS u hu).G.obj T) hT' g =
      ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T hT ((u.appLE V V' hV).hom g) := by sorry
