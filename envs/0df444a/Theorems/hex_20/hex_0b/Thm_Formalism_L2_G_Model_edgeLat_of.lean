-- Prove2me | Theorems.hex_20.hex_0b.Thm_Formalism_L2_G_Model_edgeLat_of
-- name    : Formalism.L2.G.Model.edgeLat_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:49:42.671507+00:00
-- url     : https://prove2.me/theorems/200bfcea-a94a-4a60-9387-01ef99393b58
-- title:
--   Model: edge Lat of
-- statement:
--   The Model construction uses the edge Lat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/EdgeLatOfG.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/EdgeLatOfG.lean#L122-L128

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.L2.G.Model.edgeLat_of (h : HidaSetting p n' W Qq O Kf ι σ j w) (m r : ℕ) (e : Edge W Qq (m + 1))
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hgE : IsEdgeBasis p r e g) :
    (∀ s, extO O ι σ s e.src = colSpan O (la_tw ι σ s g)) ∧
      (∀ s, LeAt p ι σ w s e = colSpan O (la_tw ι σ s g * lb_D (m + 1) r (algebraMap O Kf w))) ∧
      (∀ s, extO O ι σ s e.tgt = colSpan O (la_tw ι σ s g * lb_D (m + 1) r (algebraMap O Kf w) *
          lb_D (m + 1) r (algebraMap O Kf w))) := by sorry
