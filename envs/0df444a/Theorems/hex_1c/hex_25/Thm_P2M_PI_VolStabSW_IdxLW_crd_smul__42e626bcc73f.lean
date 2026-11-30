-- Prove2me | Theorems.hex_1c.hex_25.Thm_P2M_PI_VolStabSW_IdxLW_crd_smul__42e626bcc73f
-- name    : P2M_PI_VolStabSW_IdxLW_crd_smul__42e626bcc73f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:58:13.013143+00:00
-- url     : https://prove2.me/theorems/1c25458e-9b14-479d-a287-1e0cbe898c96
-- title:
--   P2 M PI Vol Stab SW Idx LW crd smul  42e626bcc73f: P2 M PI Vol Stab SW Idx LW crd smul  42e626bcc73f
-- statement:
--   The P2 M PI Vol Stab SW Idx LW crd smul  42e626bcc73f construction uses the P2 M PI Vol Stab SW Idx LW crd smul  42e626bcc73f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensHIL.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensHIL.lean#L49-L52

import Mathlib
import Definitions.hex_14.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHI
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_da.hex_a0.Def_ReciprocityTheory_ResidueCardinality_ArtinOntoB
import Definitions.hex_d8.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHIL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open PI.VolStabSW.IdxLW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsLocalRing
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {E : Type} [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E) (a M : ℕ)

theorem P2M_PI_VolStabSW_IdxLW_crd_smul__42e626bcc73f (s : Fv F v) (y : Fv F v ⊗[F] E) (k : Fin d) :
    (Algebra.TensorProduct.basis (Fv F v) b).repr (s • y) k =
      s * (Algebra.TensorProduct.basis (Fv F v) b).repr y k := by sorry

alias «PI».«VolStabSW».«IdxLW».«crd_smul'» := P2M_PI_VolStabSW_IdxLW_crd_smul__42e626bcc73f
