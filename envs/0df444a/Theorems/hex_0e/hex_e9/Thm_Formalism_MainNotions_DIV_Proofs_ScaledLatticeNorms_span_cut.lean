-- Prove2me | Theorems.hex_0e.hex_e9.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_span_cut
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.span_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:37:41.585585+00:00
-- url     : https://prove2.me/theorems/0ee9cabb-9dad-556b-a167-23171baf70bd
-- title:
--   Scaled Lattice Norms: span cut
-- statement:
--   The Scaled Lattice Norms construction uses the span cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L264-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L264-L306

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_70.hex_4c.Thm_PI_Dv_Tr_span_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.span_cut {G : Type} [Group G] [Fintype G] (A : HLat K) (ρ : Representation K G A.V)
    (hG : IsGLat A ρ) (P : Pair K G) :
    Submodule.span K ((cut A ρ (eps P) A.L : Submodule (𝓞 K) A.V) : Set A.V) =
      LinearMap.range (ρ.asAlgebraHom (eps P)) := by sorry
