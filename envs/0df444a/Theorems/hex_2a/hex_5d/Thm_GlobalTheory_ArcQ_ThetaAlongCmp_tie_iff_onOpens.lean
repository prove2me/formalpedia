-- Prove2me | Theorems.hex_2a.hex_5d.Thm_GlobalTheory_ArcQ_ThetaAlongCmp_tie_iff_onOpens
-- name    : GlobalTheory.ArcQ.ThetaAlongCmp.tie_iff_onOpens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:24:02.784813+00:00
-- url     : https://prove2.me/theorems/2a5d27b1-ed94-5376-a30d-66a60b92134b
-- title:
--   Theta Along Cmp: tie iff on Opens
-- statement:
--   The Theta Along Cmp construction uses the tie iff on Opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessThetaPullback.lean#L259-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessThetaPullback.lean#L259-L292

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.ThetaAlongCmp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B B₁ B₂ : Scheme.{0}} {t : SAB H B}
  {t₁ : SAB H B₁} {T : SAB H B₂} {f : Sp V ⟶ B} {p : B₁ ⟶ Xo.X} {q : B₁ ⟶ B₂} {χ : B ⟶ B₂} {u : Sp V ⟶ B₁}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (n0 : SABMap t₁ Xo.univ.t p) (n1 : SABMap t₁ T q)
  (n2 : SABMap t T χ) (m : SABMap G t₁ u)

theorem GlobalTheory.ArcQ.ThetaAlongCmp.tie_iff_onOpens (hG : Out.GlobalFnsSt) (hx : x = u ≫ p) (hu : u ≫ q = f ≫ χ) (e₁ : m1.φ = m.φ ≫ n0.φ)
    (e₂ : m.φ ≫ n1.φ = m2.φ ≫ n2.φ) (L : RigLB t.G) (hL : L = t.PP) (Q : Out.H0 L.L 1 → Prop)
    (s : LB.Sec (PPx x)) :
    (∃ θ : LB.Sec t.PP.L, (∃ (σ : Out.H0 L.L 1) (θ' : LB.Sec L.L), Q σ ∧ SectionOfLineBundleOne σ θ' ∧ HEq θ θ') ∧ Comparison₂ m1 m2 θ s) ↔
      ∃ (σ : Out.H0 L.L 1) (g₁ : Gx x ⟶ t₁.G.left) (g₂ : Gx x ⟶ t.G.left) (w₂ : LB.Iso L.L (T.PP.L.pull n2.φ))
        (w₁ : LB.Iso t₁.PP.L (T.PP.L.pull n1.φ)) (w₀ : LB.Iso t₁.PP.L (Xo.univ.t.PP.L.pull n0.φ)),
        Q σ ∧ g₁ ≫ n0.φ = (snd (Over.mk x) Xo.univ.t.G).left ∧
        g₁ ≫ t₁.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ u ∧
        g₂ ≫ n2.φ = g₁ ≫ n1.φ ∧ g₂ ≫ t.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ f ∧
        IsRigIso n2.cm L T.PP w₂ ∧ IsRigIso n1.cm t₁.PP T.PP w₁ ∧ IsRigIso n0.cm t₁.PP Xo.univ.t.PP w₀ ∧
        OnOpens n0 n1 n2 L g₁ g₂ w₀ w₁ w₂ σ s := by sorry
