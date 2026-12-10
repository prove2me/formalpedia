-- Prove2me | Theorems.hex_38.hex_da.Thm_GlobalTheory_CompanionTheory_CIFlatPf_isArtinianRing_fibre_quotient
-- name    : GlobalTheory.CompanionTheory.CIFlatPf.isArtinianRing_fibre_quotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:01:10.877016+00:00
-- url     : https://prove2.me/theorems/38da1676-b201-54f3-9c1d-c16e621a970e
-- title:
--   CIFlat Pf: is Artinian Ring fibre quotient
-- statement:
--   The CIFlat Pf construction uses the is Artinian Ring fibre quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L210-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L210-L246

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_04.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FlatQuotientWeaklyRegular
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocalizationOfIsStandardSmooth
import Definitions.hex_32.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplex
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct RingTheory.Sequence
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CIFlatPf

theorem GlobalTheory.CompanionTheory.CIFlatPf.isArtinianRing_fibre_quotient (R C : Type) [CommRing R] [CommRing C] [Algebra R C] (p : Ideal R) [p.IsPrime]
    {g : ℕ} (f : Fin g → C) [Algebra.QuasiFinite R (C ⧸ Ideal.span (Set.range f))] :
    IsArtinianRing (p.Fiber C ⧸ Ideal.span (Set.range fun i => (1 : p.ResidueField) ⊗ₜ[R] f i)) := by sorry
