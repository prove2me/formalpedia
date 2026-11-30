-- Prove2me | solution 1 for Formalism.UG.P.unitary_group_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T12:09:26.649012+00:00
-- url     : https://prove2.me/submissions/1e09fc61-dab5-4998-9e15-84ddcf229c68

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Theorems.hex_4a.hex_a3.Thm_Formalism_UG_P_transport_bc_mem
import Theorems.hex_fc.hex_4b.Thm_Formalism_UG_P_transport_symm_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
namespace Formalism.UG.P
theorem _root_.solution : Formalism.UG.UJTransport := by
  intro A B _ _ n _ _ σ σ' φ h J
  have hs := transport_symm_comp σ σ' φ h
  refine ⟨{ toFun := fun g => ⟨bc (φ : A →+* B) g, transport_bc_mem σ σ' φ h J g g.2⟩
            invFun := fun g => ⟨bc (φ.symm : B →+* A) g, by
              have hm := transport_bc_mem σ' σ (φ.symm : B →+* A) hs (J.map φ) g g.2
              have hJ : (J.map φ).map (φ.symm : B →+* A) = J := by ext i j; simp
              rwa [hJ] at hm⟩
            left_inv := fun g => by
              apply Subtype.ext; apply Units.ext; ext i j; simp [bc]
            right_inv := fun g => by
              apply Subtype.ext; apply Units.ext; ext i j; simp [bc]
            map_mul' := fun a b => by
              apply Subtype.ext; simp }, fun g => rfl⟩
end Formalism.UG.P
