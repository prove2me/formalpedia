-- Prove2me | Theorems.hex_24.hex_8c.Thm_GlobalTheory_ShFam_Cell_inComp_of_le
-- name    : GlobalTheory.ShFam.Cell.inComp_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:07:36.101621+00:00
-- url     : https://prove2.me/theorems/248c7df0-5836-5226-814d-38588a8f3168
-- title:
--   Cell: in Comp of le
-- statement:
--   The Cell construction uses the in Comp of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameUnique.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameUnique.lean#L16-L42

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingDominatesPointStatement
import Definitions.hex_29.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSmoothStatement
import Definitions.hex_77.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusEigenFrameCompatStatement
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointExtendsCharacterStatement
import Definitions.hex_88.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSectionStatement
import Definitions.hex_ba.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameTransitionStatement
import Definitions.hex_60.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUnique
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell

theorem GlobalTheory.ShFam.Cell.inComp_of_le : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F} {σ : c.F →+* ℂ} {N : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ N}, ∀ (Φ : FlagTor Z e U) {V : (gen Z).Opens} (hV : IsAffineOpen V) {φV : c.F →+* Γ(gen Z, V)} (f₀ : EigFrame Z φV (hV.fromSpec ≫ genι Z)), hV.fromSpec ≫ genStr Z = spMap φV → ∀ (w : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ))) (i : U.Comp) (t t' : PrimeSpectrum (MvPolynomial (Cell.Coord Dw) Γ(gen Z, V))), t ≤ t' → Cell.InComp Φ hV f₀ w i t → Cell.InComp Φ hV f₀ w i t' := by sorry
