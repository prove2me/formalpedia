-- Prove2me | solution 1 for PIW.NormChiNBi.kset_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:28.679083+00:00
-- url     : https://prove2.me/submissions/a69676c9-1637-465e-9336-697f2aef73b7

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)
namespace PIW.NormChiNBi
theorem _root_.solution {k : I.Gf} (hk : k ∈ I.Kset) {y : VA I} (hy : y ∈ I.Lf) : I.fmat k *ᵥ y ∈ I.Lf := by
  have h' : ∀ x, x ∈ I.Lf ↔ I.fmat k *ᵥ x ∈ I.Lf := hk
  exact (h' y).1 hy
end PIW.NormChiNBi
