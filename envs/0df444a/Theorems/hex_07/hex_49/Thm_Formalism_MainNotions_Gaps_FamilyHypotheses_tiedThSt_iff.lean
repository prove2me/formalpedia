-- Prove2me | Theorems.hex_07.hex_49.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_tiedThSt_iff
-- name    : Formalism.MainNotions.Gaps.FamilyHypotheses.tiedThSt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:58:38.975542+00:00
-- url     : https://prove2.me/theorems/0749de7a-f30c-5adc-b7ec-c01a9d1c13a3
-- title:
--   Family Hypotheses: tied Th St iff
-- statement:
--   The Family Hypotheses construction uses the tied Th St iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L202-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L202-L217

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

theorem Formalism.MainNotions.Gaps.FamilyHypotheses.tiedThSt_iff {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT Gc : ℝ} :
    TiedThSt F I dat hI iW hiW hinj EX large₂ H C2 A2 CR CT Gc ↔
      ∀ j (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ),
        HypPage large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) H C2 A2 CR CT ka wL wF T nP nW h0 →
        SupBoundPageRows D large₂ ka →
        ShortG (toWeightAlgebra F I dat hI iW hiW j h1 h2) wF
          ((toWeightAlgebra F I dat hI iW hiW j h1 h2).Thc (Formalism.MainNotions.DIV.Cons.scalOf (toWeightFamilies F) hinj EX ka wL wF T).sF wF) (Gc * wF.size) := by sorry
