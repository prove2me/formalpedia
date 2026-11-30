-- Prove2me | Theorems.hex_0d.hex_90.Thm_GlobalTheory_CompanionTheory_Sa2Prod_idem_mul
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.idem_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:12:59.977133+00:00
-- url     : https://prove2.me/theorems/0d904d90-fcc3-501e-8ceb-1ccfb93af735
-- title:
--   Sa2 Prod: idem mul
-- statement:
--   The Sa2 Prod construction uses the idem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L148-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L148-L158

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.Sa2Prod.idem_mul {T : Finset (HeightOneSpectrum (𝓞 F))} {d : AF F}
    (hd : IsPlacesIdem (Finset.univ : Finset (InfinitePlace F)) T d) : d * d = d := by sorry
