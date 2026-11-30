-- Prove2me | Theorems.hex_3d.hex_20.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_tiedP_of
-- name    : Formalism.MainNotions.Gaps.FamilyHypotheses.tiedP_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:58:46.020395+00:00
-- url     : https://prove2.me/theorems/3d2080a9-0df6-5aef-b4cd-0b54ce5836d7
-- title:
--   Family Hypotheses: tied P of
-- statement:
--   The Family Hypotheses construction uses the tied P of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L412-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L412-L433

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (F : ShimFam D G Lev) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I)
  (hiW : ∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D F.κg j)

theorem Formalism.MainNotions.Gaps.FamilyHypotheses.tiedP_of {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ} {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT Gc Prw : ℝ} (hown : OwnPr D p)
    (hW : TiedWStP F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT Gc Prw) (hT : TiedThStP F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT Gc)
    (hZ : TiedZStP F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT Gc)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (hp : HypPage large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) H C2 A2 CR CT ka wL wF T nP nW h0) (hc : SupBoundPageRows D large₂ ka) :
    ∃ (G₀ : Formalism.MainNotions.Gaps.EtaleWeightGaps.GlobalFamilyData (toWeightAlgebra F I dat hI iW hiW j h1 h2) ka wL wF) (Sh : Finset ((toWeightFamilies F).Cusp j wF))
      (Sh0 : Finset ((toWeightFamilies F).Cusp j ((toWeightAlgebra F I dat hI iW hiW j h1 h2).wF0 wL wF))),
      Submodule.span (toWeightFamilies F).KO (Sh : Set ((toWeightFamilies F).Cusp j wF)) = ⊤ ∧
      Submodule.span (toWeightFamilies F).KO (Sh0 : Set ((toWeightFamilies F).Cusp j ((toWeightAlgebra F I dat hI iW hiW j h1 h2).wF0 wL wF))) = ⊤ ∧
      ∀ (del : ℕ) (th' : Fin del → (toWeightFamilies F).Cusp j wF) (rz : ℕ) (alz : Fin rz → Fin (WeightFamilies.dimY D j) → ℕ)
        (th0 : Fin rz → (toWeightFamilies F).Cusp j ((toWeightAlgebra F I dat hI iW hiW j h1 h2).wF0 wL wF))
        (zc : Fin rz → ((Fin (WeightFamilies.dimY D j + 1) × Fin G₀.N) →₀ ℕ) →₀ (toWeightFamilies F).Cusp j ka)
        (rq : ℕ) (th : Fin rq → (toWeightFamilies F).Mlat j ka) (iet : ℕ) (et : (toWeightFamilies F).Cusp j (Formalism.MainNotions.Gaps.EtaleWeightGaps.etWt D j iet)),
        (∀ i, th' i ∈ Sh) → (∀ k, th0 k ∈ Sh0) → ZSel (refill G₀ del th' rz alz th0 zc rq th iet et) T →
        (refill G₀ del th' rz alz th0 zc rq th iet et).TiedW (Formalism.MainNotions.DIV.Cons.scalOfP (toWeightFamilies F) hinj EX p ka wL wF T) Gc Prw ∧
        (refill G₀ del th' rz alz th0 zc rq th iet et).TiedTh (Formalism.MainNotions.DIV.Cons.scalOfP (toWeightFamilies F) hinj EX p ka wL wF T) Gc ∧
        (refill G₀ del th' rz alz th0 zc rq th iet et).TiedZ (Formalism.MainNotions.DIV.Cons.scalOfP (toWeightFamilies F) hinj EX p ka wL wF T) T Gc := by sorry
