-- Prove2me | Theorems.hex_30.hex_be.Thm_P2M_GlobalTheory_ConjTransport_mem_Dec_iff__e820569ad2d5
-- name    : P2M_GlobalTheory_ConjTransport_mem_Dec_iff__e820569ad2d5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:52.53246+00:00
-- url     : https://prove2.me/theorems/30be3b5f-14fe-5228-a000-a78715e43741
-- title:
--   P2 M Global Theory Conj Transport mem Dec iff  e820569ad2d5: P2 M Global Theory Conj Transport mem Dec iff  e820569ad2d5
-- statement:
--   The P2 M Global Theory Conj Transport mem Dec iff  e820569ad2d5 construction uses the P2 M Global Theory Conj Transport mem Dec iff  e820569ad2d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjGenTransportExists.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjGenTransportExists.lean#L65-L72

import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_78.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjGenTransportExists
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Pointwise
open GlobalTheory GlobalTheory.ConjTransport
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem P2M_GlobalTheory_ConjTransport_mem_Dec_iff__e820569ad2d5 {A : ValuationSubring Ω} {σ : G E Ω} :
    σ ∈ Dec (F := E) A ↔ ∀ y, σ y ∈ A ↔ y ∈ A := by sorry

alias «GlobalTheory».«ConjTransport».«mem_Dec_iff'» := P2M_GlobalTheory_ConjTransport_mem_Dec_iff__e820569ad2d5
