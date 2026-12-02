-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:08.384285+00:00
-- url     : https://prove2.me/submissions/a91f191a-e317-4a00-957e-9e56f315468d

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 3).pUpper = 1 / 2 := rfl
end Besicovitch
