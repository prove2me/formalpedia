-- Prove2me | Theorems.hex_34.hex_63.Thm_CVQKD_Purification_physicalEveEquiv_ket
-- name    : CVQKD.Purification.physicalEveEquiv_ket
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:04.265488+00:00
-- url     : https://prove2.me/theorems/3463157c-6234-5477-a51b-d27d1f373487
-- title:
--   physical Eve Equiv ket (Purification.FullCopyTensor)
-- statement:
--   In the `CVQKD.Purification.FullCopyTensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.physicalEveEquiv_ket`) establishes the formalized property **physical Eve Equiv ket** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   Module context: Full, untruncated identification of the four-species physical Fock space with AB tensor its canonical copy. This interface preserves every occupation coefficient and is distinct from the earlier two-cutoff wrapper.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 9 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.physicalEveEquiv_ket` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.physicalEveEquiv_ket (n : ℕ) (d e : Occupation (ABModes n)) : physicalEveEquiv n (occupationKet (pairedOccupation n d e)) = eveProduct (occupationKet d) (occupationKet e)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FullCopyTensor.lean#L86-L99

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section
/-! Full, untruncated identification of the four-species physical Fock
space with AB tensor its canonical copy. This interface preserves every
occupation coefficient and is distinct from the earlier two-cutoff wrapper. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexConjugate
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution CVQKD.TraceClass
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Purification.physicalEveEquiv_ket (n : ℕ) (d e : Occupation (ABModes n)) :
    physicalEveEquiv n (occupationKet (pairedOccupation n d e)) =
      eveProduct (occupationKet d) (occupationKet e) := by sorry
