-- Prove2me | solution 2 for Formalism.L2.G.RelativeIndexFlags.bc_ph_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:21:06.280912+00:00
-- url     : https://prove2.me/submissions/d676e01e-dad4-4311-92c2-0fea6251e0a9

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {p : ℕ} {G : GAtP p} (A : LocAt F E n G)
theorem solution (v : Fin G.P.nV) (γ : GL (Fin n) E) :
    bc (A.ph v) (bc (prV (E := E) (A.pl v).1) (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ)) = bc (A.phE v) γ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
